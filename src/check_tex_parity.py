"""Parse actual LaTeX table cells in paper/main.tex and verify exact parity
against src/results_summary.json and the audited Lean declaration list.
"""

import json
import os
import pathlib
import re


def strip_tex(s):
    s = s.strip()
    s = s.replace("$", "").replace("\\times", "x").replace("\\,", "")
    s = s.replace("\\mathrm{", "").replace("\\operatorname{", "").replace("\\wr", "wr")
    s = s.replace("\\mathrm", "").replace("}", "").replace("{", "")
    s = s.replace("\\_", "_")
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def extract_rows_between(tex, begin_marker, end_marker):
    i = tex.index(begin_marker)
    j = tex.index(end_marker, i)
    block = tex[i:j]
    rows = []
    for line in block.splitlines():
        line = line.strip()
        if not line or line.startswith("%") or line.startswith(("\\toprule", "\\midrule", "\\bottomrule", "\\end", "\\caption", "\\label")):
            continue
        if line.endswith("\\\\"):
            line = line[:-2].strip()
        if "&" in line:
            rows.append([c.strip() for c in line.split("&")])
    return rows


def main():
    root = pathlib.Path(os.path.dirname(os.path.abspath(__file__))).parent
    data = json.loads((root / "src" / "results_summary.json").read_text(encoding="utf-8"))
    tex = (root / "paper" / "main.tex").read_text(encoding="utf-8")

    # 1. Check zero em/en dashes and zero tilde in author
    assert "\u2014" not in tex, "em-dash found in paper/main.tex"
    assert "\u2013" not in tex, "en-dash found in paper/main.tex"
    assert "Llu\\'is" not in tex and "Lluís" not in tex, "tilde/accent found in author name"
    assert "\\author{Lluis Eriksson}" in tex

    # 2. Check Table 1: Solvable groups exhaustive verification
    solv_rows = extract_rows_between(tex, "% BEGIN_SOLVABLE_TABLE", "% END_SOLVABLE_TABLE")
    assert len(solv_rows) == len(data["solvable_table"]), f"solvable row count mismatch: {len(solv_rows)} vs {len(data['solvable_table'])}"
    for r_tex, r_json in zip(solv_rows, data["solvable_table"]):
        assert int(r_tex[1].replace("$", "").strip()) == r_json["order"]
        assert int(r_tex[2].replace("$", "").strip()) == r_json["subgroups"]
        assert int(r_tex[3].replace("$", "").strip()) == r_json["normals"]
        assert int(r_tex[4].replace("$", "").strip()) == r_json["boolean_intervals"]
        assert int(r_tex[5].replace("$", "").strip()) == r_json["normal_factorizations"]
        assert int(r_tex[6].replace("$", "").strip()) == r_json["normal_strippings"]
        assert int(r_tex[7].replace("$", "").strip()) == r_json["min_phi_hat"]

    # 3. Check Table 2: Concrete non-GC and extremal examples
    ex_rows = extract_rows_between(tex, "% BEGIN_EXAMPLES_TABLE", "% END_EXAMPLES_TABLE")
    assert len(ex_rows) == len(data["concrete_examples"]), f"example row count mismatch: {len(ex_rows)} vs {len(data['concrete_examples'])}"
    for r_tex, r_json in zip(ex_rows, data["concrete_examples"]):
        assert int(r_tex[1].replace("$", "").strip()) == r_json["rank"]
        assert int(r_tex[2].replace("$", "").strip()) == r_json["index"]
        gc_tex = r_tex[3].strip().lower()
        assert gc_tex == ("yes" if r_json["gc"] else "no")
        assert int(r_tex[5].replace("$", "").strip()) == r_json["phi_hat"]
        assert int(r_tex[6].replace("$", "").strip()) == r_json["phi"]

    # 4. Check Table 3: Question 3.25 p-groups
    pg_rows = extract_rows_between(tex, "% BEGIN_Q325_PG_TABLE", "% END_Q325_PG_TABLE")
    assert len(pg_rows) == len(data["q325_pgroups"]), f"p-group row count mismatch"
    for r_tex, r_json in zip(pg_rows, data["q325_pgroups"]):
        assert int(r_tex[1].replace("$", "").strip()) == r_json["order"]
        cyc_tex = r_tex[2].strip().lower()
        assert cyc_tex == ("yes" if r_json["Z_cyclic"] else "no")
        if r_json["Z_cyclic"]:
            assert int(r_tex[3].replace("$", "").strip()) == r_json["witness_order"]
            assert int(r_tex[4].replace("$", "").strip()) == r_json["bottom_rank"]
            assert int(r_tex[5].replace("$", "").strip()) == r_json["phi_hat_bottom"]
        else:
            assert r_tex[3].strip() == "none"

    # 5. Check Lean declaration parity with AuditAxioms.lean
    audit = (root / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited_decls = re.findall(r"#print axioms BooleanIntervals\.([A-Za-z0-9_]+)", audit)
    assert len(audited_decls) == 36, f"expected 36 audited decls, got {len(audited_decls)}"
    assert f"AUDIT_OK: {len(audited_decls)} declarations audited" in audit
    lean_rows = extract_rows_between(tex, "% BEGIN_LEAN_TABLE", "% END_LEAN_TABLE")
    assert len(lean_rows) == len(audited_decls), f"lean table row count mismatch: {len(lean_rows)} vs {len(audited_decls)}"
    tex_decls = [r[0].replace("\\texttt{", "").replace("}", "").replace("\\_", "_").strip() for r in lean_rows]
    assert tex_decls == audited_decls, f"Lean declaration list mismatch"

    print(f"TEX_PARITY_OK: solvable={len(solv_rows)} examples={len(ex_rows)} pgroups={len(pg_rows)} lean={len(lean_rows)}")


if __name__ == "__main__":
    main()

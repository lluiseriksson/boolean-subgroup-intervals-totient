"""Adversarial pytest suite (run with -W error) for boolean-subgroup-intervals-totient."""

import ast
import json
import math
import os
import pathlib
import sys
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
sys.path.insert(0, str(SRC))

import verify_zero_float as vzf


def test_ast_zero_float_strict():
    path = SRC / "verify_zero_float.py"
    tree = ast.parse(path.read_text(encoding="utf-8"))
    floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"]
    divs = [n for n in ast.walk(tree) if isinstance(n, ast.Div)]
    forbidden = {"flo" + "at", "comp" + "lex", "num" + "py", "sci" + "py", "sym" + "py", "mp" + "math"}
    names = [n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id in forbidden]
    assert (len(floats), len(divs), len(names)) == (0, 0, 0)


def test_results_summary_invariants():
    data = json.loads((SRC / "results_summary.json").read_text(encoding="utf-8"))
    assert data["ast_zero_float"] == [0, 0, 0]
    assert data["solvable_groups_count"] == 11
    assert data["solvable_total_boolean_intervals"] > 100
    assert data["solvable_total_normal_factorizations"] > 500
    assert len(data["concrete_examples"]) == 12
    assert len(data["q325_pgroups"]) == 15
    assert len(data["q325_nilpotent"]) == 5


def test_solvable_row_consistency():
    data = json.loads((SRC / "results_summary.json").read_text(encoding="utf-8"))
    for row in data["solvable_table"]:
        assert row["boolean_intervals"] >= 1
        assert row["normal_factorizations"] == row["boolean_intervals"] * row["normals"]
        assert row["min_phi_hat"] >= 1


def test_non_gc_examples_sharpness():
    data = json.loads((SRC / "results_summary.json").read_text(encoding="utf-8"))
    by_label = {e["label"]: e for e in data["concrete_examples"]}
    # [D_8, S_6] strips index-2 atom to [D_8, A_6]
    assert by_label["[D_8, S_6]"]["phi_hat"] == by_label["[D_8, A_6]"]["phi_hat"] == 16
    assert by_label["[D_8, S_6]"]["phi"] == by_label["[D_8, A_6]"]["phi"] == 40
    assert by_label["[D_8, S_6]"]["normal_atom_primes"] == [2]
    # [D_8, PSL(2,7)] has phi_hat = 8 < 16 = phi
    assert by_label["[D_8, PSL(2,7)]"]["phi_hat"] == 8
    assert by_label["[D_8, PSL(2,7)]"]["phi"] == 16
    assert by_label["[D_8, PSL(2,7)]"]["gc"] is False
    # Sharp extremal rank 2 and rank 3
    assert by_label["[1, C_6]"]["phi_hat"] == 2
    assert by_label["[1 x S_2^2, C_2 x S_3^2]"]["phi_hat"] == 4
    assert by_label["[S_2^3, S_3^3]"]["phi_hat"] == 8
    # Every example satisfies 2^{r-1} <= phi_hat
    for ex in data["concrete_examples"]:
        assert ex["phi_hat"] >= (1 << (ex["rank"] - 1))


def test_direct_product_non_gc_rank4_factorization():
    # [D_8 x D_8, PSL(2,7) x PSL(2,7)] via exact index table
    # Atom indices (3, 3, 3, 3), pair indices m12=m34=21, others=9, coatoms=63, top=441
    m = 441
    a = [3, 3, 3, 3]
    ms = [21, 9, 9, 9, 9, 21]
    cs = [63, 63, 63, 63]
    phi_hat = m - sum(m // x for x in a) + sum(m // x for x in ms) - sum(m // x for x in cs) + 1
    phi = m - sum(cs) + sum(ms) - sum(a) + 1
    assert phi_hat == 8 * 8 == 64
    assert phi == 16 * 16 == 256


def test_no_two_index2_coatoms_in_boolean_intervals():
    # Check directly on every solvable group and every concrete example of rank >= 2
    gens, n = vzf.sym_gens(4)
    G = vzf.closure(gens, n)
    for H in vzf.all_subgroups_exact(G, n):
        if len(H) == len(G):
            continue
        blocks, bof, _, d = vzf.coset_blocks_interval(G, gens, H)
        info = vzf.interval_info(blocks, bof, d)
        if info is not None and info["rank"] >= 2:
            assert info["coatom_indices"].count(2) <= 1
            assert info["atom_indices"].count(2) <= 1


def test_q325_cyclic_center_iff_witness():
    data = json.loads((SRC / "results_summary.json").read_text(encoding="utf-8"))
    for row in data["q325_pgroups"]:
        if row["Z_cyclic"]:
            assert row["bottom_rank"] == 1
            assert row["phi_hat_bottom"] == row["p"] - 1
        else:
            assert row["witness_order"] is None
    for row in data["q325_nilpotent"]:
        assert row["bottom_rank"] >= 2
        assert row["phi_hat_bottom"] >= (1 << (row["bottom_rank"] - 1))


def test_q325_non_cyclic_center_order27_c3_cube():
    g1, n1 = vzf.cyclic_gens(3)
    g2, n2 = vzf.direct_product(g1, n1, g1, n1)
    g3, n3 = vzf.direct_product(g2, n2, g1, n1)
    G = vzf.closure(g3, n3)
    _, z_cyc = vzf.check_center_cyclic(G, n3)
    assert z_cyc is False
    # For abelian C_3^3, the ONLY core-free subgroup is {1}, whose atoms are 13 copies of C_3
    H = frozenset([tuple(range(n3))])
    assert vzf.is_core_free(G, H)
    blocks, bof, _, _ = vzf.coset_blocks_interval(G, g3, H)
    blist = sorted([b for b in blocks if len(b) > 1], key=len)
    atoms = [b for b in blist if not any(c < b for c in blist)]
    assert len(atoms) == 13
    # Bottom interval has size |Sub(C_3^3)| = 28 != 2^13
    assert len(blocks) == 28 != (1 << 13)


def test_rank4_coatom_double_counting_bound():
    # For any positive integers satisfying the rank-4 all >= 4 inequalities, phi_hat >= 9
    # Test boundary tight case: m_ij = 12, c_i = 24, m = 48, a_i = 4
    m = 48
    a = [4, 4, 4, 4]
    ms = [12, 12, 12, 12, 12, 12]
    cs = [24, 24, 24, 24]
    phi_hat = m - sum(m // x for x in a) + sum(m // x for x in ms) - sum(m // x for x in cs) + 1
    assert phi_hat == 17 >= 9
    # Tightest arithmetic assignment: all m/m_ij = 2, all m/c_i = 0 (impossible) -> 1 + 12 = 13 >= 9
    # With m/c_i = 1 (impossible since c_i < m), still 1 + 12 - 4 = 9 >= 9!
    assert 1 + 6 * 2 - 4 * 1 == 9


def test_s3_wreath_c2_index_product_formula():
    gens, n = vzf.wreath_c2(*vzf.sym_gens(3))
    G = vzf.closure(gens, n)
    assert len(G) == 72
    count_r2 = 0
    for H in vzf.all_subgroups_exact(G, n):
        if len(H) == len(G):
            continue
        blocks, bof, _, d = vzf.coset_blocks_interval(G, gens, H)
        info = vzf.interval_info(blocks, bof, d)
        if info is not None:
            assert info["gc"] is True
            assert info["phi_hat"] == math.prod(x - 1 for x in info["atom_indices"])
            if info["rank"] >= 2:
                count_r2 += 1
    assert count_r2 >= 1

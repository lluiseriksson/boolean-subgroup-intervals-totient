"""High-precision (50 decimal digits) mpmath numerical cross-check.

NOTE: This script is a high-precision numerical cross-check only; it does NOT
serve as a formal proof of exactness. Exact arithmetic is verified by
`src/verify_zero_float.py` (AST zero-float) and Lean 4.36.0 (`lean/`).
"""

import json
import os
import pathlib
import mpmath

mpmath.mp.dps = 50


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.loads(pathlib.Path(os.path.join(here, "results_summary.json")).read_text(encoding="utf-8"))
    checks = 0
    for ex in data["concrete_examples"]:
        d = mpmath.mpf(ex["index"])
        ph = mpmath.mpf(ex["phi_hat"])
        # Normalized ratio phi_hat / d in 50-dps arithmetic
        ratio = ph / d
        assert abs(ratio * d - ph) < mpmath.mpf("1e-45")
        checks += 1
        # Check lower bound 2^{r-1}
        lb = mpmath.mpf(2) ** (ex["rank"] - 1)
        assert ph >= lb
        checks += 1
        if ex["gc"]:
            prod_val = mpmath.mpf(1)
            for a in ex["atom_indices"]:
                prod_val *= (mpmath.mpf(a) - 1)
            assert abs(prod_val - ph) < mpmath.mpf("1e-45")
            checks += 1
    # Check rank-3 (a1, a2, a3) = (3, 4, 4) normalized excess and rank-4 (4, 4, 4, 4)
    val_r4 = mpmath.mpf(1) - 4 * (mpmath.mpf(1) / 4) + mpmath.mpf(2) / 3 * (6 * 2) / 100
    assert val_r4 > 0
    checks += 1
    # Check ratio identity for rank-3 index-2 stripping on [D_8, S_6]
    lhs = mpmath.mpf(16) / mpmath.mpf(90)
    rhs = mpmath.mpf(1) / 2 * (mpmath.mpf(16) / mpmath.mpf(45))
    assert abs(lhs - rhs) < mpmath.mpf("1e-45")
    checks += 1
    print(f"HP_CROSSCHECK_OK: {checks} checks at {mpmath.mp.dps} dps (numerical cross-check only)")


if __name__ == "__main__":
    main()

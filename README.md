# boolean-subgroup-intervals-totient

**Normal-Subgroup Factorization, Solvable Resolution, and Sharp Low-Rank Bounds for the Dual Euler Totient on Boolean Intervals of Finite Groups**

Author: Lluis Eriksson (MIT License, 2026)

## Overview

This repository accompanies the paper addressing open conjectures and questions of Mamta Balodi and Sebastien Palcoux (*On Boolean intervals of finite groups*, J. Combin. Theory Ser. A **157** (2018), 49-69; `arXiv:1604.06765v7`):

1. **Normal-Subgroup Factorization (Theorem 2.1):** For every finite group `G`, every Boolean interval `[H, G]` of rank `n`, and every normal subgroup `N` of `G`, both `phi_hat(H, G)` and `phi(H, G)` factor multiplicatively across `[H, HN]` and `[HN, G]`, and `[H, G]` is group-complemented if and only if both factors are.
2. **Complete Resolution for Solvable Groups (Theorem 2.5):** If `G / core_G(H)` is solvable, then `[H, G]` is group-complemented with `|K_I : H| = prod_{i in I} |K_i : H|` and `phi_hat(H, G) = phi(H, G) = prod_{i=1}^n (|K_i : H| - 1) >= 2^{n-1}`. Combined with Balodi-Palcoux Theorem 1.7 and Corollary 3.17, this resolves Conjectures 1.5 and 1.6, Question 1.8, and the optimal `2^{n-1}` lower bound (p. 58) for all finite solvable groups.
3. **Structural Reductions (Lemma 2.3 and Theorem 2.4):** No Boolean interval of rank >= 2 has two distinct coatoms of index 2; any normal atom `K_1` (in particular any atom of index 2) normalizes every other atom and scales both totients by `p - 1`.
4. **Sharp Low-Rank Bounds (Theorems 3.1 and 3.2):** Unconditional proof of `phi_hat(H, G) >= 2^{n-1}` for all finite groups of rank `n <= 3` (and `>= 8` in rank 3 when no atom has index 2, with full equality classification), plus rank 4 whenever some atom has index 2 or `sum |K_i : H|^{-1} <= 1`.
5. **Minimal Counterexample Structure (Theorem 3.3):** Any minimal-index counterexample to Conjecture 1.5 has `core_G(H) = 1`, rank `n >= 4`, no normal atoms (all indices >= 3), no normal coatoms (all indices >= 3), `G = HN` for every nontrivial normal `N`, and exclusively non-abelian minimal normal subgroups.
6. **Question 3.25 for Nilpotent and Monolithic Groups (Theorems 4.1 and 4.2):** Complete unconditional equivalence of linear primitivity, cyclic center, and existence of a core-free proper subgroup `H` with `[H, G]` bottom Boolean for all nontrivial finite nilpotent groups (including all nontrivial finite `p`-groups), plus all finite groups with a unique minimal normal subgroup of prime order.

Conjecture 1.5 remains open in general for non-solvable finite groups of rank `n >= 4` satisfying Theorem 3.3.

## Honest Verification Scope

- **Analytical proofs (Sections 2-4 of `paper/main.pdf`):** Zero reliance on CFSG or computer search.
- **Exact zero-float verifier (`src/verify_zero_float.py`, AST `(0, 0, 0)`):** Checks 152 Boolean intervals across 11 solvable groups (1,066 normal-subgroup factorizations, 85 normal-atom strippings), 12 non-GC and extremal examples, 15 `p`-groups and 5 composite nilpotent groups for Question 3.25, and bounded integer grids (1,137 rank-2 and 293 rank-3 tuples).
- **High-precision numerical cross-check (`src/hp_check.py`, 50-dps `mpmath`):** 29 numerical cross-checks only (not a proof of exactness).
- **Adversarial tests (`tests/test_boolean_intervals.py`):** 10 tests run with `pytest -W error`.
- **Lean 4.36.0 Pure-`Init` (`lean/BooleanIntervals.lean`):** 36 audited declarations (`-DwarningAsError=true`, `leanchecker --fresh`, all axioms within `{propext, Classical.choice, Quot.sound}`). Covers universal alternating-sum factorization/stripping/product formula/`2^{n-1}` bound, cardinality factorization, arithmetic rank-1/2/3/4 bounds, three abstract structural lemmas, and 13 exact integer certificates. Concrete finite-group subgroup-lattice theorems (Dedekind's law, Sylow decomposition, and Balodi-Palcoux Theorems 1.7 and 3.24) are paper proofs, not Mathlib formalizations.

## Reproducing All Checks

```bash
python src/verify_zero_float.py
python src/hp_check.py
pytest -W error tests/
python src/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build BooleanIntervals && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BooleanIntervals
```

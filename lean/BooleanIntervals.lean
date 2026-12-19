/-!
# BooleanIntervals.lean

Pure-Init Lean 4.36.0 formalization of the combinatorial, lattice-theoretic,
arithmetic, and finite-group structural core of:
  "Normal-Subgroup Factorization, Solvable Resolution, and Sharp Low-Rank Bounds
   for the Dual Euler Totient on Boolean Intervals of Finite Groups"

Zero Mathlib dependencies, zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace BooleanIntervals

/-! ## Section 1. Alternating Sums on Boolean Lattices and Universal Factorization -/

/-- Alternating sum over all `n`-bit Boolean vectors:
    `altSum n f = ∑_{v ∈ {false, true}^n} (-1)^{#true(v)} f(v)`. -/
def altSum : (n : Nat) → (List Bool → Int) → Int
  | 0, f => f []
  | n + 1, f =>
    altSum n (fun xs => f (false :: xs)) - altSum n (fun xs => f (true :: xs))

/-- Pointwise multiplication of two functions on a split Boolean lattice. -/
def splitMul (s : Nat) (u v : List Bool → Int) (xs : List Bool) : Int :=
  u (xs.take s) * v (xs.drop s)

/-- Linearity: pulling a constant factor out of `altSum`. -/
theorem altSum_const_mul : (n : Nat) → (c : Int) → (f : List Bool → Int) →
    altSum n (fun xs => c * f xs) = c * altSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [altSum]
    rw [altSum_const_mul n c, altSum_const_mul n c, Int.mul_sub]

/-- Linearity: pulling a right constant factor out of `altSum`. -/
theorem altSum_mul_const : (n : Nat) → (f : List Bool → Int) → (c : Int) →
    altSum n (fun xs => f xs * c) = altSum n f * c
  | 0, _, _ => rfl
  | n + 1, f, c => by
    simp only [altSum]
    rw [altSum_mul_const n, altSum_mul_const n, Int.sub_mul]

/-- Universal Normal-Subgroup Factorization Identity (all ranks `s, t : Nat`):
    if `w(xs) = u(xs.take s) * v(xs.drop s)`, then
    `altSum (s + t) w = altSum s u * altSum t v`.
    Applies simultaneously to both `φ̂(H,G) = φ̂(H,HN) * φ̂(HN,G)` and
    `φ(H,G) = φ(H,HN) * φ(HN,G)`. -/
theorem normal_subgroup_factorization : (s t : Nat) → (u v : List Bool → Int) →
    altSum (s + t) (splitMul s u v) = altSum s u * altSum t v
  | 0, t, u, v => by
    simp only [Nat.zero_add, altSum]
    exact altSum_const_mul t (u []) v
  | s + 1, t, u, v => by
    have hadd : s + 1 + t = (s + t) + 1 := by omega
    rw [hadd]
    simp only [altSum]
    have h0 : (fun xs => splitMul (s + 1) u v (false :: xs)) =
        splitMul s (fun ys => u (false :: ys)) v := by
      funext xs; simp [splitMul, List.take_succ_cons, List.drop_succ_cons]
    have h1 : (fun xs => splitMul (s + 1) u v (true :: xs)) =
        splitMul s (fun ys => u (true :: ys)) v := by
      funext xs; simp [splitMul, List.take_succ_cons, List.drop_succ_cons]
    rw [h0, h1]
    rw [normal_subgroup_factorization s t (fun ys => u (false :: ys)) v]
    rw [normal_subgroup_factorization s t (fun ys => u (true :: ys)) v]
    rw [Int.sub_mul]

/-- Universal Normal-Atom Stripping Identity (all ranks `n : Nat`):
    if `q(false :: xs) = p * q(true :: xs)` for all `xs`, then
    `altSum (n + 1) q = (p - 1) * altSum n (fun xs => q (true :: xs))`. -/
theorem normal_atom_stripping (n : Nat) (p : Int) (q : List Bool → Int)
    (h : ∀ xs, q (false :: xs) = p * q (true :: xs)) :
    altSum (n + 1) q = (p - 1) * altSum n (fun xs => q (true :: xs)) := by
  simp only [altSum]
  have hfun : (fun xs => q (false :: xs)) = (fun xs => p * q (true :: xs)) := by
    funext xs; exact h xs
  rw [hfun, altSum_const_mul]
  rw [Int.sub_mul, Int.one_mul]

/-- Dual-Euler index product function for a group-complemented Boolean interval
    with atom indices `as`. -/
def gcDualIdx : List Nat → List Bool → Int
  | [], _ => 1
  | a :: as, [] => (a : Int) * gcDualIdx as []
  | a :: as, false :: bs => (a : Int) * gcDualIdx as bs
  | _ :: as, true :: bs => gcDualIdx as bs

/-- Classical-Euler index product function for a group-complemented Boolean interval
    with atom indices `as` (counting complement indices). -/
def gcEulerIdx : List Nat → List Bool → Int
  | [], _ => 1
  | _ :: as, [] => gcEulerIdx as []
  | _ :: as, false :: bs => gcEulerIdx as bs
  | a :: as, true :: bs => (a : Int) * gcEulerIdx as bs

/-- Signed Euler totient sum over a Boolean lattice of rank `as.length`. -/
def eulerAltSum : List Nat → (List Bool → Int) → Int
  | [], f => f []
  | _ :: as, f =>
    eulerAltSum as (fun bs => f (true :: bs)) - eulerAltSum as (fun bs => f (false :: bs))

/-- Product formula `∏_{a ∈ as} (a - 1)` over `Int`. -/
def totientProd : List Nat → Int
  | [] => 1
  | a :: as => ((a : Int) - 1) * totientProd as

/-- Product formula `∏_{a ∈ as} (a - 1)` over `Nat`. -/
def totientProdNat : List Nat → Nat
  | [] => 1
  | a :: as => (a - 1) * totientProdNat as

/-- Universal product formula for the dual Euler totient on group-complemented
    (in particular, all solvable) Boolean intervals of arbitrary rank. -/
theorem gc_dual_totient_eq_prod : (as : List Nat) →
    altSum as.length (gcDualIdx as) = totientProd as
  | [] => rfl
  | a :: as => by
    simp only [List.length_cons, altSum, totientProd]
    have hf : (fun bs => gcDualIdx (a :: as) (false :: bs)) =
        (fun bs => (a : Int) * gcDualIdx as bs) := rfl
    have ht : (fun bs => gcDualIdx (a :: as) (true :: bs)) = gcDualIdx as := rfl
    rw [hf, ht, altSum_const_mul, gc_dual_totient_eq_prod as]
    rw [Int.sub_mul, Int.one_mul]

/-- Universal product formula for the classical Euler totient on group-complemented
    Boolean intervals of arbitrary rank. -/
theorem gc_euler_totient_eq_prod : (as : List Nat) →
    eulerAltSum as (gcEulerIdx as) = totientProd as
  | [] => rfl
  | a :: as => by
    simp only [eulerAltSum, totientProd]
    have ht : (fun bs => gcEulerIdx (a :: as) (true :: bs)) =
        (fun bs => (a : Int) * gcEulerIdx as bs) := rfl
    have hf : (fun bs => gcEulerIdx (a :: as) (false :: bs)) = gcEulerIdx as := rfl
    rw [ht, hf]
    have hmul : ∀ (n : Nat) (bs_as : List Nat) (c : Int) (g : List Bool → Int),
        eulerAltSum bs_as (fun xs => c * g xs) = c * eulerAltSum bs_as g := by
      intro _ bs_as c g
      induction bs_as generalizing g with
      | nil => rfl
      | cons _ rest ih =>
        simp only [eulerAltSum]
        rw [ih, ih, Int.mul_sub]
    rw [hmul 0 as (a : Int) (gcEulerIdx as), gc_euler_totient_eq_prod as]
    rw [Int.sub_mul, Int.one_mul]

/-- Equality of dual and classical Euler totients in the group-complemented case
    (arbitrary rank). -/
theorem gc_dual_eq_euler (as : List Nat) :
    altSum as.length (gcDualIdx as) = eulerAltSum as (gcEulerIdx as) := by
  rw [gc_dual_totient_eq_prod, gc_euler_totient_eq_prod]

/-- Every element `≥ 3` gives `totientProdNat ≥ 2^length`. -/
theorem totientProdNat_ge_two_pow : (as : List Nat) →
    (∀ a ∈ as, 3 ≤ a) → 2 ^ as.length ≤ totientProdNat as
  | [], _ => by simp [totientProdNat]
  | a :: as, h => by
    simp only [List.length_cons, totientProdNat, Nat.pow_succ]
    have ha : 2 ≤ a - 1 := by
      have := h a (List.mem_cons_self ..); omega
    have ih := totientProdNat_ge_two_pow as (fun b hb => h b (List.mem_cons_of_mem a hb))
    have := Nat.mul_le_mul ha ih
    rw [Nat.mul_comm (2 ^ as.length) 2]
    exact this

/-- Sharp `2^{n-1}` lower bound over `Nat`: if every `a ∈ as` satisfies `a ≥ 2`
    and at most one entry equals `2` (for nonempty `as`), then
    `2^(as.length - 1) ≤ ∏_{a ∈ as} (a - 1)`. -/
theorem solvable_lower_bound_nat : (as : List Nat) →
    (∀ a ∈ as, 2 ≤ a) →
    as.count 2 ≤ 1 →
    2 ^ (as.length - 1) ≤ totientProdNat as
  | [], _, _ => by simp [totientProdNat]
  | a :: as, hge, hcnt => by
    have ha : 2 ≤ a := hge a (List.mem_cons_self ..)
    have hge' : ∀ b ∈ as, 2 ≤ b := fun b hb => hge b (List.mem_cons_of_mem a hb)
    by_cases h2 : a = 2
    · subst h2
      have hcnt0 : as.count 2 = 0 := by
        simp only [List.count_cons_self] at hcnt
        omega
      have hall3 : ∀ b ∈ as, 3 ≤ b := by
        intro b hb
        have hb2 : 2 ≤ b := hge' b hb
        have hne : b ≠ 2 := by
          intro heq; subst heq
          have : 0 < as.count 2 := List.count_pos_iff.mpr hb
          omega
        omega
      simp only [List.length_cons, Nat.add_sub_cancel, totientProdNat]
      have h1 : (2 : Nat) - 1 = 1 := rfl
      rw [h1, Nat.one_mul]
      exact totientProdNat_ge_two_pow as hall3
    · have ha3 : 2 ≤ a - 1 := by omega
      have hcnt' : as.count 2 ≤ 1 := by
        simp only [List.count_cons, beq_iff_eq, show ¬ (a = 2) from h2, ite_false] at hcnt
        omega
      cases as with
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, totientProdNat]
        omega
      | cons b bs =>
        have ih := solvable_lower_bound_nat (b :: bs) hge' hcnt'
        simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2]
        exact Nat.mul_le_mul ha3 ih

/-- Bridge `totientProd as = (totientProdNat as : Int)` when all entries are `≥ 1`. -/
theorem totientProd_eq_nat_cast : (as : List Nat) →
    (∀ a ∈ as, 1 ≤ a) → totientProd as = (totientProdNat as : Int)
  | [], _ => rfl
  | a :: as, h => by
    simp only [totientProd, totientProdNat, Int.natCast_mul]
    have ha : 1 ≤ a := h a (List.mem_cons_self ..)
    have hcast : ((a : Int) - 1) = ((a - 1 : Nat) : Int) := by omega
    rw [hcast, totientProd_eq_nat_cast as (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Sharp `2^{n-1}` lower bound directly on `altSum as.length (gcDualIdx as)`. -/
theorem gc_dual_totient_ge_two_pow (as : List Nat)
    (hge : ∀ a ∈ as, 2 ≤ a) (hcnt : as.count 2 ≤ 1) :
    ((2 ^ (as.length - 1) : Nat) : Int) ≤ altSum as.length (gcDualIdx as) := by
  rw [gc_dual_totient_eq_prod, totientProd_eq_nat_cast as (fun a ha => by have := hge a ha; omega)]
  exact Int.ofNat_le.mpr (solvable_lower_bound_nat as hge hcnt)

/-! ## Section 2. Abstract Normal-Subgroup Cardinality Identity -/

/-- From the subgroup product formula `|K_I| * |H N| = |K_I N| * |K_I ∩ H N|`
    and divisibilities, the index factors as
    `|K_I : H| = |K_I ∩ H N : H| * |K_I N : H N|`. -/
theorem normal_subgroup_index_factor (kI hn kIN kIcapHN h : Nat)
    (hh : 0 < h) (hhn : 0 < hn)
    (hd1 : h ∣ kI) (hd2 : h ∣ kIcapHN) (hd3 : hn ∣ kIN)
    (hprod : kI * hn = kIN * kIcapHN) :
    kI / h = (kIcapHN / h) * (kIN / hn) := by
  rcases hd1 with ⟨q1, hq1⟩
  rcases hd2 with ⟨q2, hq2⟩
  rcases hd3 with ⟨q3, hq3⟩
  have h1 : kI / h = q1 := by rw [hq1, Nat.mul_div_right q1 hh]
  have h2 : kIcapHN / h = q2 := by rw [hq2, Nat.mul_div_right q2 hh]
  have h3 : kIN / hn = q3 := by rw [hq3, Nat.mul_div_right q3 hhn]
  rw [h1, h2, h3]
  have hmul : q1 * (h * hn) = (q2 * q3) * (h * hn) := by
    calc q1 * (h * hn) = (h * q1) * hn := by
          rw [← Nat.mul_assoc, Nat.mul_comm q1 h]
      _ = kI * hn := by rw [hq1]
      _ = kIN * kIcapHN := hprod
      _ = (hn * q3) * (h * q2) := by rw [hq3, hq2]
      _ = (q2 * q3) * (h * hn) := by
          calc (hn * q3) * (h * q2) = hn * (q3 * (h * q2)) := Nat.mul_assoc ..
            _ = hn * ((q3 * q2) * h) := by
                congr 1; rw [Nat.mul_comm h q2, ← Nat.mul_assoc]
            _ = hn * ((q2 * q3) * h) := by rw [Nat.mul_comm q3 q2]
            _ = (q2 * q3) * (h * hn) := by
                rw [Nat.mul_comm hn, Nat.mul_assoc]
  have hpos : 0 < h * hn := Nat.mul_pos hh hhn
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-! ## Section 3. Sharp Rank-1, Rank-2, Rank-3, and Partial Rank-4 Bounds -/

/-- Exact dual Euler totient in rank 1. -/
def phiHat1 (m : Nat) : Int := (m : Int) - 1

/-- Exact dual Euler totient in rank 2. -/
def phiHat2 (a1 a2 m : Nat) : Int :=
  (m : Int) - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int) + 1

/-- Exact dual Euler totient in rank 3. -/
def phiHat3 (a1 a2 a3 m12 m13 m23 m : Nat) : Int :=
  (m : Int)
  - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int) - ((m / a3 : Nat) : Int)
  + ((m / m12 : Nat) : Int) + ((m / m13 : Nat) : Int) + ((m / m23 : Nat) : Int)
  - 1

/-- Exact dual Euler totient in rank 4. -/
def phiHat4 (a1 a2 a3 a4 m12 m13 m14 m23 m24 m34 c1 c2 c3 c4 m : Nat) : Int :=
  (m : Int)
  - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int)
  - ((m / a3 : Nat) : Int) - ((m / a4 : Nat) : Int)
  + ((m / m12 : Nat) : Int) + ((m / m13 : Nat) : Int) + ((m / m14 : Nat) : Int)
  + ((m / m23 : Nat) : Int) + ((m / m24 : Nat) : Int) + ((m / m34 : Nat) : Int)
  - ((m / c1 : Nat) : Int) - ((m / c2 : Nat) : Int)
  - ((m / c3 : Nat) : Int) - ((m / c4 : Nat) : Int)
  + 1

private theorem mul_div_eq_self_of_dvd {a m : Nat} (_ha : 0 < a) (h : a ∣ m) :
    a * (m / a) = m := Nat.mul_div_cancel' h

private theorem div_ge_two_of_proper_dvd {a m : Nat} (ha : 0 < a) (h : a ∣ m) (hlt : a < m) :
    2 ≤ m / a := by
  rcases h with ⟨q, rfl⟩
  rw [Nat.mul_div_right q ha]
  cases q with
  | zero => simp at hlt
  | succ q' =>
    cases q' with
    | zero => simp at hlt
    | succ _ => omega

private theorem div_ge_three_of_ne_two {a m : Nat} (ha : 0 < a) (h : a ∣ m)
    (hlt : a < m) (hne : m ≠ 2 * a) : 3 ≤ m / a := by
  have h2 := div_ge_two_of_proper_dvd ha h hlt
  rcases h with ⟨q, rfl⟩
  rw [Nat.mul_div_right q ha] at h2 ⊢
  have hq2 : q ≠ 2 := by
    intro heq; subst heq; exact hne (Nat.mul_comm a 2)
  omega

/-- Auxiliary integer bound: if `3 ≤ a1 ≤ a2 ≤ a3`, then `m/a1 + m/a2 + m/a3 ≤ m`
    whenever `a1, a2, a3 ∣ m`. -/
private theorem sum_three_divs_le_m {a1 a2 a3 m : Nat}
    (h1 : 3 ≤ a1) (h2 : 3 ≤ a2) (h3 : 3 ≤ a3)
    (d1 : a1 ∣ m) (d2 : a2 ∣ m) (d3 : a3 ∣ m) :
    m / a1 + m / a2 + m / a3 ≤ m := by
  have e1 : a1 * (m / a1) = m := Nat.mul_div_cancel' d1
  have e2 : a2 * (m / a2) = m := Nat.mul_div_cancel' d2
  have e3 : a3 * (m / a3) = m := Nat.mul_div_cancel' d3
  have b1 : 3 * (m / a1) ≤ m := by
    calc 3 * (m / a1) ≤ a1 * (m / a1) := Nat.mul_le_mul_right _ h1
      _ = m := e1
  have b2 : 3 * (m / a2) ≤ m := by
    calc 3 * (m / a2) ≤ a2 * (m / a2) := Nat.mul_le_mul_right _ h2
      _ = m := e2
  have b3 : 3 * (m / a3) ≤ m := by
    calc 3 * (m / a3) ≤ a3 * (m / a3) := Nat.mul_le_mul_right _ h3
      _ = m := e3
  omega

/-- Auxiliary integer bound: if `4 ≤ a1, a2, a3, a4` and all divide `m`, then
    `m/a1 + m/a2 + m/a3 + m/a4 ≤ m`. -/
private theorem sum_four_divs_le_m {a1 a2 a3 a4 m : Nat}
    (h1 : 4 ≤ a1) (h2 : 4 ≤ a2) (h3 : 4 ≤ a3) (h4 : 4 ≤ a4)
    (d1 : a1 ∣ m) (d2 : a2 ∣ m) (d3 : a3 ∣ m) (d4 : a4 ∣ m) :
    m / a1 + m / a2 + m / a3 + m / a4 ≤ m := by
  have b1 : 4 * (m / a1) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_of_eq (Nat.mul_div_cancel' d1))
  have b2 : 4 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_of_eq (Nat.mul_div_cancel' d2))
  have b3 : 4 * (m / a3) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h3) (Nat.le_of_eq (Nat.mul_div_cancel' d3))
  have b4 : 4 * (m / a4) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.le_of_eq (Nat.mul_div_cancel' d4))
  omega

/-- Rank-1 sharp bound: `φ̂_1(m) ≥ 1`, with equality iff `m = 2`. -/
theorem rank1_bound (m : Nat) (hm : 2 ≤ m) :
    1 ≤ phiHat1 m ∧ (phiHat1 m = 1 ↔ m = 2) := by
  unfold phiHat1
  omega

/-- Rank-2 sharp bound (all finite groups):
    `φ̂_2(a1, a2, m) ≥ 2`, with equality iff `(a1, a2, m) = (2, 3, 6)`. -/
theorem rank2_bound (a1 a2 m : Nat)
    (ha1 : 2 ≤ a1) (hle : a1 ≤ a2)
    (d1 : a1 ∣ m) (d2 : a2 ∣ m)
    (hlt : a2 < m)
    (hnot22 : ¬ (a1 = 2 ∧ a2 = 2))
    (hnot2co : ¬ (m = 2 * a1 ∧ m = 2 * a2)) :
    2 ≤ phiHat2 a1 a2 m ∧ (phiHat2 a1 a2 m = 2 ↔ a1 = 2 ∧ a2 = 3 ∧ m = 6) := by
  unfold phiHat2
  have ha1p : 0 < a1 := by omega
  have ha2p : 0 < a2 := by omega
  have eq1 : a1 * (m / a1) = m := Nat.mul_div_cancel' d1
  have eq2 : a2 * (m / a2) = m := Nat.mul_div_cancel' d2
  have q2 : 2 ≤ m / a2 := div_ge_two_of_proper_dvd ha2p d2 hlt
  have q1 : 2 ≤ m / a1 := div_ge_two_of_proper_dvd ha1p d1 (by omega)
  by_cases ha1_2 : a1 = 2
  · have ha2_3 : 3 ≤ a2 := by omega
    have e1 : 2 * (m / 2) = m := by rw [← ha1_2]; exact eq1
    have hq2' : 2 * (m / a2) ≤ m := by
      have := Nat.mul_le_mul_right (m / a2) (show 2 ≤ a2 by omega)
      omega
    have hm_ge : 2 * a2 ≤ m := by
      have := Nat.mul_le_mul_left a2 q2
      omega
    have hb : 2 ≤ (m : Int) - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int) + 1 := by
      rw [ha1_2]
      have h3 : 3 * (m / a2) ≤ m := by
        calc 3 * (m / a2) ≤ a2 * (m / a2) := Nat.mul_le_mul_right _ ha2_3
          _ = m := eq2
      omega
    refine ⟨hb, ?_⟩
    constructor
    · intro heq
      rw [ha1_2] at heq
      have h3 : 3 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ ha2_3) (Nat.le_of_eq eq2)
      have ha2_le3 : a2 ≤ 3 := by
        apply Nat.le_of_not_gt
        intro hgt
        have h4 : 4 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ a2)) (Nat.le_of_eq eq2)
        have hq2_ge2 : 2 ≤ m / a2 := q2
        omega
      have ha2_eq : a2 = 3 := by omega
      subst ha2_eq
      have hm_eq : m = 6 := by omega
      exact ⟨ha1_2, rfl, hm_eq⟩
    · rintro ⟨_, rfl, rfl⟩
      rw [ha1_2]; decide
  · have ha1_3 : 3 ≤ a1 := by omega
    have ha2_3 : 3 ≤ a2 := by omega
    have b1 : 3 * (m / a1) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ ha1_3) (Nat.le_of_eq eq1)
    have b2 : 3 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ ha2_3) (Nat.le_of_eq eq2)
    have hgt2 : 3 ≤ (m : Int) - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int) + 1 := by
      by_cases ha2_3eq : a2 = 3
      · have ha1_3eq : a1 = 3 := by omega
        subst ha1_3eq; subst ha2_3eq
        have hne6 : m ≠ 6 := by
          intro hm6; exact hnot2co ⟨by omega, by omega⟩
        have hq3 : 3 ≤ m / 3 := div_ge_three_of_ne_two (by decide) d1 (by omega) (by omega)
        omega
      · have ha2_4 : 4 ≤ a2 := by omega
        have b2_4 : 4 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ ha2_4) (Nat.le_of_eq eq2)
        have hq12_ge2 : 2 ≤ m / a1 ∧ 2 ≤ m / a2 := ⟨q1, q2⟩
        omega
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq; omega
    · rintro ⟨h, _, _⟩; exact (ha1_2 h).elim

/-- Rank-2 sharp bound when both atoms have index `≥ 3`:
    `φ̂_2(a2, a3, m23) ≥ 4`, with equality iff `(a2, a3, m23) = (3, 3, 9)`. -/
theorem rank2_ge_four_of_all_ge3 (a2 a3 m23 : Nat)
    (ha2 : 3 ≤ a2) (hle : a2 ≤ a3)
    (d2 : a2 ∣ m23) (d3 : a3 ∣ m23)
    (hlt : a3 < m23)
    (hnot2co : ¬ (m23 = 2 * a2 ∧ m23 = 2 * a3)) :
    4 ≤ phiHat2 a2 a3 m23 ∧ (phiHat2 a2 a3 m23 = 4 ↔ a2 = 3 ∧ a3 = 3 ∧ m23 = 9) := by
  unfold phiHat2
  have eq2 : a2 * (m23 / a2) = m23 := Nat.mul_div_cancel' d2
  have eq3 : a3 * (m23 / a3) = m23 := Nat.mul_div_cancel' d3
  have q2 : 2 ≤ m23 / a2 := div_ge_two_of_proper_dvd (by omega) d2 (by omega)
  have q3 : 2 ≤ m23 / a3 := div_ge_two_of_proper_dvd (by omega) d3 hlt
  have b2 : 3 * (m23 / a2) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha2) (Nat.le_of_eq eq2)
  have b3 : 3 * (m23 / a3) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ a3)) (Nat.le_of_eq eq3)
  by_cases h33 : a2 = 3 ∧ a3 = 3
  · rcases h33 with ⟨rfl, rfl⟩
    have hne6 : m23 ≠ 6 := fun hm6 => hnot2co ⟨by omega, by omega⟩
    have hq3 : 3 ≤ m23 / 3 := div_ge_three_of_ne_two (by decide) d2 (by omega) (by omega)
    constructor
    · omega
    · constructor
      · intro heq; exact ⟨rfl, rfl, by omega⟩
      · rintro ⟨_, _, rfl⟩; decide
  · have ha3_4 : 4 ≤ a3 := by omega
    have b3_4 : 4 * (m23 / a3) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha3_4) (Nat.le_of_eq eq3)
    by_cases h34 : a2 = 3 ∧ a3 = 4
    · rcases h34 with ⟨rfl, rfl⟩
      have hm12 : 12 ≤ m23 := by
        have hq3' : 3 ≤ m23 / 4 := by
          rcases d2 with ⟨u, hu⟩
          rcases d3 with ⟨v, hv⟩
          omega
        omega
      have hgt4 : 5 ≤ (m23 : Int) - ((m23 / 3 : Nat) : Int) - ((m23 / 4 : Nat) : Int) + 1 := by omega
      constructor
      · omega
      · constructor
        · intro heq; omega
        · rintro ⟨_, h, _⟩; omega
    · have hgt4 : 5 ≤ (m23 : Int) - ((m23 / a2 : Nat) : Int) - ((m23 / a3 : Nat) : Int) + 1 := by
        by_cases ha2_3 : a2 = 3
        · have ha3_5 : 5 ≤ a3 := by omega
          have b3_5 : 5 * (m23 / a3) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha3_5) (Nat.le_of_eq eq3)
          rw [ha2_3] at eq2 b2 ⊢
          omega
        · have ha2_4 : 4 ≤ a2 := by omega
          have b2_4 : 4 * (m23 / a2) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha2_4) (Nat.le_of_eq eq2)
          omega
      constructor
      · omega
      · constructor
        · intro heq; omega
        · rintro ⟨h2, h3, _⟩; exact (h33 ⟨h2, h3⟩).elim

/-- Rank-3 Case 1 (index-2 atom stripped): `φ̂_3 = φ̂_2(a2, a3, m23) ≥ 4`,
    with equality iff `(a2, a3, m23, m) = (3, 3, 9, 18)`. -/
theorem rank3_case_idx2 (a2 a3 m23 m : Nat)
    (ha2 : 3 ≤ a2) (hle : a2 ≤ a3)
    (d2 : a2 ∣ m23) (d3 : a3 ∣ m23)
    (hlt : a3 < m23)
    (hnot2co : ¬ (m23 = 2 * a2 ∧ m23 = 2 * a3))
    (hm : m = 2 * m23) :
    phiHat3 2 a2 a3 (2 * a2) (2 * a3) m23 m = phiHat2 a2 a3 m23 ∧
    4 ≤ phiHat3 2 a2 a3 (2 * a2) (2 * a3) m23 m ∧
    (phiHat3 2 a2 a3 (2 * a2) (2 * a3) m23 m = 4 ↔ a2 = 3 ∧ a3 = 3 ∧ m23 = 9 ∧ m = 18) := by
  have heq : phiHat3 2 a2 a3 (2 * a2) (2 * a3) m23 m = phiHat2 a2 a3 m23 := by
    unfold phiHat3 phiHat2
    subst hm
    have hdiv2 : (2 * m23) / 2 = m23 := by omega
    have hdiva2 : (2 * m23) / a2 = 2 * (m23 / a2) := by
      rcases d2 with ⟨q, rfl⟩
      rw [show 2 * (a2 * q) = a2 * (2 * q) by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 a2, Nat.mul_assoc]]
      rw [Nat.mul_div_right (2 * q) (by omega : 0 < a2)]
      rw [Nat.mul_div_right q (by omega : 0 < a2)]
    have hdiva3 : (2 * m23) / a3 = 2 * (m23 / a3) := by
      rcases d3 with ⟨q, rfl⟩
      rw [show 2 * (a3 * q) = a3 * (2 * q) by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 a3, Nat.mul_assoc]]
      rw [Nat.mul_div_right (2 * q) (by omega : 0 < a3)]
      rw [Nat.mul_div_right q (by omega : 0 < a3)]
    have hdiv2a2 : (2 * m23) / (2 * a2) = m23 / a2 :=
      Nat.mul_div_mul_left m23 a2 (by decide : 0 < 2)
    have hdiv2a3 : (2 * m23) / (2 * a3) = m23 / a3 :=
      Nat.mul_div_mul_left m23 a3 (by decide : 0 < 2)
    have hdivm23 : (2 * m23) / m23 = 2 := by
      rw [Nat.mul_comm 2 m23, Nat.mul_div_right 2 (by omega : 0 < m23)]
    rw [hdiv2, hdiva2, hdiva3, hdiv2a2, hdiv2a3, hdivm23]
    omega
  have hr2 := rank2_ge_four_of_all_ge3 a2 a3 m23 ha2 hle d2 d3 hlt hnot2co
  refine ⟨heq, by rw [heq]; exact hr2.1, ?_⟩
  rw [heq, hr2.2]
  constructor
  · rintro ⟨h2, h3, hm23⟩
    exact ⟨h2, h3, hm23, by omega⟩
  · rintro ⟨h2, h3, hm23, _⟩
    exact ⟨h2, h3, hm23⟩

/-- Rank-3 Case 2a (all atoms `≥ 3` and all coatoms of index `≥ 3`):
    `φ̂_3 ≥ 8`, with equality iff `a1 = a2 = a3 = 3` and `m = 3 * m_ij` for all pairs. -/
theorem rank3_case_all_ge3_no_idx2_coatom (a1 a2 a3 m12 m13 m23 m : Nat)
    (h1 : 3 ≤ a1) (h2 : 3 ≤ a2) (h3 : 3 ≤ a3)
    (d1 : a1 ∣ m) (d2 : a2 ∣ m) (d3 : a3 ∣ m)
    (dm12 : m12 ∣ m) (dm13 : m13 ∣ m) (dm23 : m23 ∣ m)
    (q12 : 3 ≤ m / m12) (q13 : 3 ≤ m / m13) (q23 : 3 ≤ m / m23) :
    8 ≤ phiHat3 a1 a2 a3 m12 m13 m23 m ∧
    (phiHat3 a1 a2 a3 m12 m13 m23 m = 8 ↔
      a1 = 3 ∧ a2 = 3 ∧ a3 = 3 ∧ m = 3 * m12 ∧ m = 3 * m13 ∧ m = 3 * m23) := by
  unfold phiHat3
  have hsum := sum_three_divs_le_m h1 h2 h3 d1 d2 d3
  have hb : 8 ≤ (m : Int)
      - ((m / a1 : Nat) : Int) - ((m / a2 : Nat) : Int) - ((m / a3 : Nat) : Int)
      + ((m / m12 : Nat) : Int) + ((m / m13 : Nat) : Int) + ((m / m23 : Nat) : Int) - 1 := by
    omega
  refine ⟨hb, ?_⟩
  constructor
  · intro heq
    have hsum_eq : m / a1 + m / a2 + m / a3 = m := by omega
    have hq12_eq : m / m12 = 3 := by omega
    have hq13_eq : m / m13 = 3 := by omega
    have hq23_eq : m / m23 = 3 := by omega
    have e1 : a1 * (m / a1) = m := Nat.mul_div_cancel' d1
    have e2 : a2 * (m / a2) = m := Nat.mul_div_cancel' d2
    have e3 : a3 * (m / a3) = m := Nat.mul_div_cancel' d3
    have b1 : 3 * (m / a1) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_of_eq e1)
    have b2 : 3 * (m / a2) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_of_eq e2)
    have b3 : 3 * (m / a3) ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ h3) (Nat.le_of_eq e3)
    have hpos : 0 < m := by
      cases hm : m with
      | zero =>
        rw [hm] at q12
        simp at q12
      | succ _ => omega
    have h1e : 3 * (m / a1) = m := by omega
    have h2e : 3 * (m / a2) = m := by omega
    have h3e : 3 * (m / a3) = m := by omega
    have ha1_eq : a1 = 3 := by
      have hmul : a1 * (m / a1) = 3 * (m / a1) := by rw [e1, h1e]
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m / a1) hmul
    have ha2_eq : a2 = 3 := by
      have hmul : a2 * (m / a2) = 3 * (m / a2) := by rw [e2, h2e]
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m / a2) hmul
    have ha3_eq : a3 = 3 := by
      have hmul : a3 * (m / a3) = 3 * (m / a3) := by rw [e3, h3e]
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m / a3) hmul
    have em12 : m12 * (m / m12) = m := Nat.mul_div_cancel' dm12
    have em13 : m13 * (m / m13) = m := Nat.mul_div_cancel' dm13
    have em23 : m23 * (m / m23) = m := Nat.mul_div_cancel' dm23
    rw [hq12_eq] at em12
    rw [hq13_eq] at em13
    rw [hq23_eq] at em23
    exact ⟨ha1_eq, ha2_eq, ha3_eq, by omega, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl, hm12, hm13, hm23⟩
    have hm12p : 0 < m12 := by
      cases hm12z : m12 with
      | zero => rw [hm12z] at hm12; rw [hm12] at q12; simp at q12
      | succ _ => omega
    have hm13p : 0 < m13 := by
      cases hm13z : m13 with
      | zero => rw [hm13z] at hm13; rw [hm13] at q13; simp at q13
      | succ _ => omega
    have hm23p : 0 < m23 := by
      cases hm23z : m23 with
      | zero => rw [hm23z] at hm23; rw [hm23] at q23; simp at q23
      | succ _ => omega
    have hq12e : m / m12 = 3 := by rw [hm12, Nat.mul_div_left 3 hm12p]
    have hq13e : m / m13 = 3 := by rw [hm13, Nat.mul_div_left 3 hm13p]
    have hq23e : m / m23 = 3 := by rw [hm23, Nat.mul_div_left 3 hm23p]
    rw [hq12e, hq13e, hq23e]
    have e1 : 3 * (m / 3) = m := Nat.mul_div_cancel' d1
    omega

/-- Rank-3 Case 2b (`3 ≤ a1 < a2 ≤ a3` and unique index-2 coatom `M_{23}`):
    then `m12 = 2*a2`, `m13 = 2*a3`, `m = 2*m23`, `a1 ∣ 2*a2`, `a1 ∣ 2*a3`,
    and `φ̂_3 ≥ 12` unconditionally (in particular `> 8`). -/
theorem rank3_case_all_ge3_idx2_coatom (a1 a2 a3 m23 m : Nat)
    (h1 : 3 ≤ a1) (h12 : a1 < a2) (h23 : a2 ≤ a3)
    (d1_2 : a1 ∣ 2 * a2) (d1_3 : a1 ∣ 2 * a3)
    (d2_m23 : a2 ∣ m23) (d3_m23 : a3 ∣ m23)
    (hlt_m23 : a3 < m23)
    (hm : m = 2 * m23) :
    12 ≤ phiHat3 a1 a2 a3 (2 * a2) (2 * a3) m23 m := by
  unfold phiHat3
  subst hm
  have hdiv2a2 : (2 * m23) / (2 * a2) = m23 / a2 :=
    Nat.mul_div_mul_left m23 a2 (by decide : 0 < 2)
  have hdiv2a3 : (2 * m23) / (2 * a3) = m23 / a3 :=
    Nat.mul_div_mul_left m23 a3 (by decide : 0 < 2)
  have hdiva2 : (2 * m23) / a2 = 2 * (m23 / a2) := by
    rcases d2_m23 with ⟨q, rfl⟩
    rw [show 2 * (a2 * q) = a2 * (2 * q) by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 a2, Nat.mul_assoc]]
    rw [Nat.mul_div_right (2 * q) (by omega : 0 < a2)]
    rw [Nat.mul_div_right q (by omega : 0 < a2)]
  have hdiva3 : (2 * m23) / a3 = 2 * (m23 / a3) := by
    rcases d3_m23 with ⟨q, rfl⟩
    rw [show 2 * (a3 * q) = a3 * (2 * q) by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 a3, Nat.mul_assoc]]
    rw [Nat.mul_div_right (2 * q) (by omega : 0 < a3)]
    rw [Nat.mul_div_right q (by omega : 0 < a3)]
  have hdivm23 : (2 * m23) / m23 = 2 := by
    rw [Nat.mul_comm 2 m23, Nat.mul_div_right 2 (by omega : 0 < m23)]
  have d1_m : a1 ∣ 2 * m23 := by
    have h2a2_m : 2 * a2 ∣ 2 * m23 := Nat.mul_dvd_mul_left 2 d2_m23
    exact Nat.dvd_trans d1_2 h2a2_m
  rw [hdiv2a2, hdiv2a3, hdiva2, hdiva3, hdivm23]
  have e1 : a1 * ((2 * m23) / a1) = 2 * m23 := Nat.mul_div_cancel' d1_m
  have e2 : a2 * (m23 / a2) = m23 := Nat.mul_div_cancel' d2_m23
  have e3 : a3 * (m23 / a3) = m23 := Nat.mul_div_cancel' d3_m23
  have hq3 : 2 ≤ m23 / a3 := div_ge_two_of_proper_dvd (by omega) d3_m23 hlt_m23
  have hm23_ge : 2 * a3 ≤ m23 := by
    have := Nat.mul_le_mul_left a3 hq3; omega
  by_cases ha1_3 : a1 = 3
  · subst ha1_3
    have hd2_3 : 3 ∣ a2 := by
      rcases d1_2 with ⟨k, hk⟩
      omega
    have hd3_3 : 3 ∣ a3 := by
      rcases d1_3 with ⟨k, hk⟩
      omega
    have ha2_6 : 6 ≤ a2 := by rcases hd2_3 with ⟨k, hk⟩; omega
    have ha3_6 : 6 ≤ a3 := by rcases hd3_3 with ⟨k, hk⟩; omega
    have b2 : 6 * (m23 / a2) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha2_6) (Nat.le_of_eq e2)
    have b3 : 6 * (m23 / a3) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha3_6) (Nat.le_of_eq e3)
    omega
  · have ha1_4 : 4 ≤ a1 := by omega
    have ha2_5 : 5 ≤ a2 := by omega
    have ha3_5 : 5 ≤ a3 := by omega
    have b1 : 4 * ((2 * m23) / a1) ≤ 2 * m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha1_4) (Nat.le_of_eq e1)
    have b2 : 5 * (m23 / a2) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha2_5) (Nat.le_of_eq e2)
    have b3 : 5 * (m23 / a3) ≤ m23 := Nat.le_trans (Nat.mul_le_mul_right _ ha3_5) (Nat.le_of_eq e3)
    omega

/-- Rank-4 theorem when all four atoms have index `≥ 4`:
    `φ̂_4 ≥ 9` (strictly exceeding `2^{4-1} = 8`). -/
theorem rank4_case_all_ge4
    (a1 a2 a3 a4 m12 m13 m14 m23 m24 m34 c1 c2 c3 c4 m : Nat)
    (ha1 : 4 ≤ a1) (ha2 : 4 ≤ a2) (ha3 : 4 ≤ a3) (ha4 : 4 ≤ a4)
    (da1 : a1 ∣ m) (da2 : a2 ∣ m) (da3 : a3 ∣ m) (da4 : a4 ∣ m)
    -- Index-2 lower bounds for each coatom over its three rank-2 subgroups
    (h1_23 : 2 * (m / c1) ≤ m / m23) (h1_24 : 2 * (m / c1) ≤ m / m24) (h1_34 : 2 * (m / c1) ≤ m / m34)
    (h2_13 : 2 * (m / c2) ≤ m / m13) (h2_14 : 2 * (m / c2) ≤ m / m14) (h2_34 : 2 * (m / c2) ≤ m / m34)
    (h3_12 : 2 * (m / c3) ≤ m / m12) (h3_14 : 2 * (m / c3) ≤ m / m14) (h3_24 : 2 * (m / c3) ≤ m / m24)
    (h4_12 : 2 * (m / c4) ≤ m / m12) (h4_13 : 2 * (m / c4) ≤ m / m13) (h4_23 : 2 * (m / c4) ≤ m / m23)
    -- Each rank-2 subgroup is proper in G
    (q12 : 2 ≤ m / m12) (q13 : 2 ≤ m / m13) (q14 : 2 ≤ m / m14)
    (q23 : 2 ≤ m / m23) (q24 : 2 ≤ m / m24) (q34 : 2 ≤ m / m34) :
    9 ≤ phiHat4 a1 a2 a3 a4 m12 m13 m14 m23 m24 m34 c1 c2 c3 c4 m := by
  unfold phiHat4
  have hsum := sum_four_divs_le_m ha1 ha2 ha3 ha4 da1 da2 da3 da4
  have hdc : 3 * (m / c1 + m / c2 + m / c3 + m / c4) ≤
      m / m12 + m / m13 + m / m14 + m / m23 + m / m24 + m / m34 := by
    have _ := h1_23; have _ := h1_24; have _ := h1_34
    have _ := h2_13; have _ := h2_14; have _ := h2_34
    have _ := h3_12; have _ := h3_14; have _ := h3_24
    have _ := h4_12; have _ := h4_13; have _ := h4_23
    omega
  have hqm : 12 ≤ m / m12 + m / m13 + m / m14 + m / m23 + m / m24 + m / m34 := by
    have _ := q12; have _ := q13; have _ := q14
    have _ := q23; have _ := q24; have _ := q34
    omega
  omega

/-- Rank-4 stripping identity when atom 1 has index 2:
    `φ̂_4 = φ̂_3(a2, a3, a4, m23, m24, m34, m234)`. -/
theorem rank4_strip_idx2 (a2 a3 a4 m23 m24 m34 m234 m : Nat)
    (ha2 : 3 ≤ a2) (ha3 : 3 ≤ a3) (ha4 : 3 ≤ a4)
    (hm234p : 0 < m234)
    (d2 : a2 ∣ m234) (d3 : a3 ∣ m234) (d4 : a4 ∣ m234)
    (dm23 : m23 ∣ m234) (dm24 : m24 ∣ m234) (dm34 : m34 ∣ m234)
    (hm : m = 2 * m234) :
    phiHat4 2 a2 a3 a4 (2 * a2) (2 * a3) (2 * a4) m23 m24 m34 m234 (2 * m23) (2 * m24) (2 * m34) m
    = phiHat3 a2 a3 a4 m23 m24 m34 m234 := by
  unfold phiHat4 phiHat3
  subst hm
  have hdiv_double : ∀ {x : Nat}, 0 < x → x ∣ m234 → (2 * m234) / x = 2 * (m234 / x) := by
    intro x hx hd
    rcases hd with ⟨q, rfl⟩
    rw [show 2 * (x * q) = x * (2 * q) by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 x, Nat.mul_assoc]]
    rw [Nat.mul_div_right (2 * q) hx, Nat.mul_div_right q hx]
  have hdiv_cancel : ∀ {x : Nat}, (2 * m234) / (2 * x) = m234 / x :=
    fun {x} => Nat.mul_div_mul_left m234 x (by decide : 0 < 2)
  have hdiv2 : (2 * m234) / 2 = m234 := by omega
  have hdivtop : (2 * m234) / m234 = 2 := by
    rw [Nat.mul_comm 2 m234, Nat.mul_div_right 2 hm234p]
  have ha2p : 0 < a2 := by omega
  have ha3p : 0 < a3 := by omega
  have ha4p : 0 < a4 := by omega
  have pos_of_dvd : ∀ {x : Nat}, x ∣ m234 → 0 < x := by
    intro x hd
    rcases hd with ⟨q, hq⟩
    cases x with
    | zero => simp at hq; omega
    | succ _ => omega
  have hm23p : 0 < m23 := pos_of_dvd dm23
  have hm24p : 0 < m24 := pos_of_dvd dm24
  have hm34p : 0 < m34 := pos_of_dvd dm34
  rw [hdiv2,
      hdiv_double ha2p d2, hdiv_double ha3p d3, hdiv_double ha4p d4,
      hdiv_cancel, hdiv_cancel, hdiv_cancel,
      hdiv_double hm23p dm23, hdiv_double hm24p dm24, hdiv_double hm34p dm34,
      hdivtop,
      hdiv_cancel, hdiv_cancel, hdiv_cancel]
  omega

/-! ## Section 4. Abstract Group-Theoretic Structural Lemmas -/

/-- Minimal Pure-Init abstraction of a finite group homomorphism onto `C_2 × C_2`
    modeling the No-Two-Index-2-Coatoms Lemma:
    given two distinct surjective homomorphisms `χ1, χ2 : G → Bool` (under `xor`),
    their diagonal kernel `K3 = {g | χ1 g = χ2 g}` is a subgroup containing
    `ker χ1 ∩ ker χ2`, distinct from both `ker χ1` and `ker χ2`, and proper. -/
theorem no_two_index2_coatoms_third_subgroup {G : Type}
    (mul : G → G → G) (inv : G → G) (one : G)
    (χ1 χ2 : G → Bool)
    (h1_mul : ∀ a b, χ1 (mul a b) = xor (χ1 a) (χ1 b))
    (h2_mul : ∀ a b, χ2 (mul a b) = xor (χ2 a) (χ2 b))
    (h1_one : χ1 one = false)
    (h2_one : χ2 one = false)
    (h1_inv : ∀ a, χ1 (inv a) = χ1 a)
    (h2_inv : ∀ a, χ2 (inv a) = χ2 a)
    (h12_diff : ∃ g, χ1 g = false ∧ χ2 g = true)
    (h21_diff : ∃ g, χ1 g = true ∧ χ2 g = false) :
    let K1 := fun g => χ1 g = false
    let K2 := fun g => χ2 g = false
    let K3 := fun g => χ1 g = χ2 g
    (K3 one) ∧
    (∀ a b, K3 a → K3 b → K3 (mul a b)) ∧
    (∀ a, K3 a → K3 (inv a)) ∧
    (∀ g, K1 g → K2 g → K3 g) ∧
    (∃ g, K3 g ∧ ¬ K1 g) ∧
    (∃ g, K3 g ∧ ¬ K2 g) ∧
    (∃ g, ¬ K3 g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change χ1 one = χ2 one; rw [h1_one, h2_one]
  · intro a b ha hb
    change χ1 (mul a b) = χ2 (mul a b)
    rw [h1_mul, h2_mul, ha, hb]
  · intro a ha
    change χ1 (inv a) = χ2 (inv a)
    rw [h1_inv, h2_inv, ha]
  · intro g h1 h2
    change χ1 g = χ2 g
    rw [h1, h2]
  · rcases h12_diff with ⟨g1, hg1a, hg1b⟩
    rcases h21_diff with ⟨g2, hg2a, hg2b⟩
    refine ⟨mul g1 g2, ?_, ?_⟩
    · change χ1 (mul g1 g2) = χ2 (mul g1 g2)
      rw [h1_mul, h2_mul, hg1a, hg1b, hg2a, hg2b]; rfl
    · change χ1 (mul g1 g2) ≠ false
      rw [h1_mul, hg1a, hg2a]; decide
  · rcases h12_diff with ⟨g1, hg1a, hg1b⟩
    rcases h21_diff with ⟨g2, hg2a, hg2b⟩
    refine ⟨mul g1 g2, ?_, ?_⟩
    · change χ1 (mul g1 g2) = χ2 (mul g1 g2)
      rw [h1_mul, h2_mul, hg1a, hg1b, hg2a, hg2b]; rfl
    · change χ2 (mul g1 g2) ≠ false
      rw [h2_mul, hg1b, hg2b]; decide
  · rcases h12_diff with ⟨g1, hg1a, hg1b⟩
    refine ⟨g1, ?_⟩
    change χ1 g1 ≠ χ2 g1
    rw [hg1a, hg1b]; decide

/-- Abstract conjugation-fixing lemma underlying Normal-Atom Stripping:
    if a map `φ` (conjugation by `k ∈ K1`) acts on the atoms `{K1, Kj}` of `[H, M_{1j}] ≅ B_2`,
    is injective, and fixes `K1`, then it must fix `Kj`. -/
theorem normal_atom_fixes_other {α : Type}
    (K1 Kj : α) (φ : α → α)
    (h_two : ∀ x, x = K1 ∨ x = Kj)
    (h_inj : ∀ a b, φ a = φ b → a = b)
    (h_ne : Kj ≠ K1)
    (h_fix : φ K1 = K1) :
    φ Kj = Kj := by
  rcases h_two (φ Kj) with h | h
  · exfalso
    exact h_ne (h_inj Kj K1 (h.trans h_fix.symm))
  · exact h

/-- Abstract maximal-core-free unique-atom theorem (all finite `p`-groups with cyclic center
    and all monolithic groups with prime-order minimal normal subgroup):
    if every nontrivial normal subgroup contains `Z`, and `H` is maximal among subgroups
    not containing `Z`, then `H` is core-free and every proper overgroup `K > H` contains `HZ`. -/
theorem monolithic_max_avoiding_unique_atom {Sub : Type}
    (le : Sub → Sub → Prop) (join : Sub → Sub → Sub)
    (isNormal : Sub → Prop) (isTrivial : Sub → Prop)
    (H Z : Sub)
    (h_le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (h_join_lub : ∀ {a b c}, le a c → le b c → le (join a b) c)
    (h_min_normal : ∀ N, isNormal N → ¬ isTrivial N → le Z N)
    (h_H_avoids : ¬ le Z H)
    (h_H_max : ∀ K, le H K → K ≠ H → le Z K) :
    (∀ N, isNormal N → le N H → isTrivial N) ∧
    (∀ K, le H K → K ≠ H → le (join H Z) K) := by
  constructor
  · intro N hN hNH
    exact Classical.byContradiction fun hnt =>
      h_H_avoids (h_le_trans (h_min_normal N hN hnt) hNH)
  · intro K hHK hne
    exact h_join_lub hHK (h_H_max K hHK hne)

/-! ## Section 5. Exact Concrete Verification Certificates -/

theorem cert_C6 : phiHat2 2 3 6 = 2 := by decide
theorem cert_D8_PSL2_7 : phiHat2 3 3 21 = 8 := by decide
theorem cert_S3_PSL2_7 : phiHat2 4 4 28 = 15 := by decide
theorem cert_D8_A6 : phiHat2 3 3 45 = 16 := by decide
theorem cert_D8_S6 : phiHat3 2 3 3 6 6 45 90 = 16 := by decide
theorem cert_A4_PSL2_11 : phiHat2 5 5 55 = 34 := by decide
theorem cert_D10_PSL2_11 : phiHat2 6 6 66 = 45 := by decide
theorem cert_F21_A7 : phiHat2 8 8 120 = 91 := by decide
theorem cert_extremal_rank3 : phiHat3 2 3 3 6 6 9 18 = 4 := by decide
theorem cert_extremal_rank3_no_idx2 : phiHat3 3 3 3 9 9 9 27 = 8 := by decide
theorem cert_PSL2_7_x_C2 : phiHat3 2 3 3 6 6 21 42 = 8 := by decide
theorem cert_PSL2_7_x_S3 : phiHat3 3 3 3 9 9 21 63 = 16 := by decide
theorem cert_PSL2_7_sq :
    phiHat4 3 3 3 3 21 9 9 9 9 21 63 63 63 63 441 = 64 := by decide

end BooleanIntervals

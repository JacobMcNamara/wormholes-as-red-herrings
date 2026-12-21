module

public import Mathlib

/-!
# The numerical implication in (9.8)

Use the symmetry (9.7) to form Λⁿ X_b. By (9.8) its categorical
dimension is the generalized binomial coefficient (d_X choose n).
This file proves that nonnegativity of these coefficients for all n
implies d_X ∈ ℕ. The permutation calculation supplying nonnegativity
is separate (ProjectorPermutation and IntegralSectorDimensions).
-/

@[expose] public section

namespace Wormholes

/-- The numerator of the generalized binomial coefficient `binomial d n`. -/
noncomputable def fallingProduct (d : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (d - (k : ℝ))

/-- If all falling products are nonnegative, their real parameter is a
nonnegative integer. For a noninteger `d ≥ 0`, the product through
`⌊d⌋₊ + 1` is strictly negative: all preceding factors are positive. -/
theorem exists_nat_eq_of_fallingProduct_nonneg (d : ℝ)
    (h : ∀ n : ℕ, 0 ≤ fallingProduct d n) :
    ∃ m : ℕ, d = (m : ℝ) := by
  have hd : 0 ≤ d := by simpa [fallingProduct] using h 1
  by_contra hnat
  let m := ⌊d⌋₊
  have hne : d ≠ (m : ℝ) := fun e => hnat ⟨m, e⟩
  have hlo : (m : ℝ) < d :=
    lt_of_le_of_ne (Nat.floor_le hd) hne.symm
  have hhi : d < ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one d
  have hp : 0 < fallingProduct d (m + 1) := by
    unfold fallingProduct
    apply Finset.prod_pos
    intro k hk
    have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hk') hlo)
  have hn : fallingProduct d (m + 2) < 0 := by
    rw [show m + 2 = (m + 1) + 1 by omega, fallingProduct,
      Finset.prod_range_succ]
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hhi)
  exact (not_lt_of_ge (h (m + 2))) hn

/-- Generalized real binomial coefficients, using the finite falling-product
formula, with no restriction that the upper argument be an integer. -/
noncomputable def generalizedBinomial (d : ℝ) (n : ℕ) : ℝ :=
  fallingProduct d n / (n.factorial : ℝ)

/-- Positivity of all generalized binomial coefficients forces the upper
argument to be a nonnegative integer. This is only the numerical part of the
categorical dimension argument; its categorical hypotheses are not encoded
or assumed here. -/
theorem exists_nat_eq_of_generalizedBinomial_nonneg (d : ℝ)
    (h : ∀ n : ℕ, 0 ≤ generalizedBinomial d n) :
    ∃ m : ℕ, d = (m : ℝ) := by
  apply exists_nat_eq_of_fallingProduct_nonneg d
  intro n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hmul := mul_nonneg (h n) hn.le
  simpa [generalizedBinomial, ne_of_gt hn] using hmul

end Wormholes

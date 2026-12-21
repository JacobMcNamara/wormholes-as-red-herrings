module

public import Mathlib

/-!
# Positivity of weighted squared Gram blocks

Embed each block into the Hilbert sum of the family. The Schur product
of a weighted Gram matrix and the transpose of the unweighted Gram matrix
has exactly the prescribed kernel entries. Positivity of its quadratic
form proves the result without a restriction on the number of blocks.
-/

public section

open scoped ComplexOrder

namespace Wormholes

/-- Nonnegative weighted squared Gram blocks define a positive quadratic
form for arbitrary finite real linear combinations. -/
theorem gramBlocks_nonneg {I : Type*} {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (K : (Σ i, V i) → (Σ i, V i) → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsame : ∀ i (x y : V i), K ⟨i, x⟩ ⟨i, y⟩ = w i * ‖inner ℂ x y‖ ^ 2)
    (hdiff : ∀ i j, i ≠ j → ∀ (x : V i) (y : V j), K ⟨i, x⟩ ⟨j, y⟩ = 0)
    (s : Finset (Σ i, V i)) (c : (Σ i, V i) → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * K a b := by
  classical
  let v : s → lp V 2 := fun a => lp.single 2 a.val.1 a.val.2
  let u : s → lp V 2 := fun a => (Real.sqrt (w a.val.1) : ℂ) • v a
  let H : Matrix s s ℂ := Matrix.hadamard (Matrix.gram ℂ u) (Matrix.gram ℂ v).transpose
  have hH : H.PosSemidef := (Matrix.posSemidef_gram ℂ u).hadamard
    (Matrix.posSemidef_gram ℂ v).transpose
  have hentry (a b : s) : H a b = (K a.val b.val : ℂ) := by
    obtain ⟨⟨i, x⟩, ha⟩ := a
    obtain ⟨⟨j, y⟩, hb⟩ := b
    change (inner ℂ ((Real.sqrt (w i) : ℂ) • lp.single 2 i x)
      ((Real.sqrt (w j) : ℂ) • lp.single 2 j y)) *
      inner ℂ (lp.single 2 j y) (lp.single 2 i x) = (K ⟨i, x⟩ ⟨j, y⟩ : ℂ)
    by_cases hij : i = j
    · subst j
      simp only [inner_smul_left, inner_smul_right, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_same, Complex.conj_ofReal, hsame]
      rw [← inner_conj_symm y x]
      calc
        _ = ((Real.sqrt (w i) : ℂ) ^ 2) *
            (inner ℂ x y * (starRingEnd ℂ) (inner ℂ x y)) := by ring
        _ = (w i : ℂ) * ((‖inner ℂ x y‖ : ℂ) ^ 2) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (hw i), Complex.mul_conj']
        _ = _ := by simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    · rw [inner_smul_left, inner_smul_right, lp.inner_single_left,
        lp.single_apply_ne 2 j y hij, inner_zero_right, mul_zero, mul_zero, zero_mul,
        hdiff i j hij x y, Complex.ofReal_zero]
  have heval : RCLike.re (star (fun a : s => (c a.val : ℂ)) ⬝ᵥ
      H.mulVec (fun a : s => (c a.val : ℂ))) =
      ∑ a : s, ∑ b : s, c a.val * c b.val * K a.val b.val := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hentry]
    change (star (c a.val : ℂ) * ((K a.val b.val : ℂ) * (c b.val : ℂ))).re = _
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hnonneg := hH.re_dotProduct_nonneg (fun a : s => (c a.val : ℂ))
  rw [heval] at hnonneg
  have hsum : (∑ a : s, ∑ b : s, c a.val * c b.val * K a.val b.val) =
      ∑ a ∈ s, ∑ b ∈ s, c a * c b * K a b := by
    calc
      _ = ∑ a : s, ∑ b ∈ s, c a.val * c b * K a.val b := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_coe_sort s (fun b => c a.val * c b * K a.val b)
      _ = _ := Finset.sum_coe_sort s (fun a => ∑ b ∈ s, c a * c b * K a b)
  rwa [hsum] at hnonneg

end Wormholes

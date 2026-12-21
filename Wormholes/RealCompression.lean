module
public import Mathlib

/-!
# Real parts of positive complex matrix compressions

Taking entrywise real parts preserves positive semidefiniteness. Applying
this fact to an adjoint sandwich gives real Gram matrices for arbitrary
families of complex vectors, including repeated selections of entries.
-/
public section
open scoped ComplexOrder
namespace Wormholes
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The entrywise real part of a positive complex matrix is positive. -/
theorem real_positive_matrix {X : Matrix I I ℂ} (h : X.PosSemidef) :
    (Matrix.of (fun i j => (X i j).re)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact h.isHermitian.map Complex.re (fun z => by simp)
  · intro x
    have hn := h.re_dotProduct_nonneg (fun i => (x i : ℂ))
    change 0 ≤ (star (fun i => (x i : ℂ)) ⬝ᵥ X.mulVec (fun i => (x i : ℂ))).re at hn
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, star_trivial, Matrix.of_apply] using hn

/-- Real parts of an adjoint sandwich form a positive real matrix. -/
theorem real_compression {X : Matrix I I ℂ} (h : X.PosSemidef) (v : J → I → ℂ) :
    (Matrix.of (fun a b => (star (v a) ⬝ᵥ X.mulVec (v b)).re)).PosSemidef := by
  let B : Matrix I J ℂ := fun i a => v a i
  have hb (a b : J) : (B.conjTranspose * X * B) a b = star (v a) ⬝ᵥ X.mulVec (v b) := by
    rw [Matrix.mul_assoc]
    rfl
  simpa only [hb] using real_positive_matrix (h.conjTranspose_mul_mul_same B)

omit [Fintype I] in
/-- Selecting entries, with repetitions allowed, preserves real positivity. -/
theorem real_entry_compression {X : Matrix I I ℂ} (h : X.PosSemidef) (v : J → I) :
    (Matrix.of (fun a b => (X (v a) (v b)).re)).PosSemidef := by
  exact real_positive_matrix (h.submatrix v)

end Wormholes

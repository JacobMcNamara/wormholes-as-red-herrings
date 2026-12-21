module

public import Mathlib

/-!
# Slicing a matrix tensor factor

Contracting the first row and column factors against a fixed matrix
is a linear map. It evaluates elementary tensors by the Hermitian
trace pairing and is adjoint to tensoring by that fixed matrix.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

variable {A B I J : Type*} [Fintype A] [Fintype B]

/-- Contract the first two matrix factors against a fixed matrix. -/
def matrixSlice (u : Matrix B A ℂ) : Matrix (B × J) (A × I) ℂ →ₗ[ℂ] Matrix J I ℂ where
  toFun f j i := ∑ b, ∑ a, star (u b a) * f (b, j) (a, i)
  map_add' f g := by
    ext j i
    change (∑ b, ∑ a, star (u b a) * (f (b, j) (a, i) + g (b, j) (a, i))) =
      (∑ b, ∑ a, star (u b a) * f (b, j) (a, i)) +
        ∑ b, ∑ a, star (u b a) * g (b, j) (a, i)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext j i
    change (∑ b, ∑ a, star (u b a) * (c * f (b, j) (a, i))) =
      c * ∑ b, ∑ a, star (u b a) * f (b, j) (a, i)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring

@[simp]
theorem matrixSlice_apply (u : Matrix B A ℂ) (f : Matrix (B × J) (A × I) ℂ)
    (j : J) (i : I) :
    matrixSlice u f j i = ∑ b, ∑ a, star (u b a) * f (b, j) (a, i) := rfl

/-- Slicing an elementary tensor pairs its first factor with the fixed matrix. -/
theorem matrixSlice_tensor (u v : Matrix B A ℂ) (w : Matrix J I ℂ) :
    matrixSlice u (v ⊗ₖ w) = (uᴴ * v).trace • w := by
  ext j i
  change (∑ b, ∑ a, star (u b a) * (v b a * w j i)) =
    (∑ a, ∑ b, star (u b a) * v b a) * w j i
  simp only [Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

/-- Slicing is adjoint to tensoring for the Hermitian trace pairing. -/
theorem matrixSlice_pairing [Fintype I] [Fintype J]
    (u : Matrix B A ℂ) (w : Matrix J I ℂ) (f : Matrix (B × J) (A × I) ℂ) :
    ((u ⊗ₖ w)ᴴ * f).trace = (wᴴ * matrixSlice u f).trace := by
  let e : ((A × I) × (B × J)) ≃ ((I × J) × (B × A)) :=
    { toFun := fun z => ((z.1.2, z.2.2), (z.2.1, z.1.1))
      invFun := fun z => ((z.2.2, z.1.1), (z.2.1, z.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, matrixSlice_apply, Fintype.sum_prod_type, Finset.mul_sum] using
    (Fintype.sum_equiv e
      (fun z => star (u z.2.1 z.1.1 * w z.2.2 z.1.2) * f z.2 z.1)
      (fun z => star (w z.1.2 z.1.1) *
        (star (u z.2.1 z.2.2) * f (z.2.1, z.1.2) (z.2.2, z.1.1))) (by
        intro z
        change star (u z.2.1 z.1.1 * w z.2.2 z.1.2) * f z.2 z.1 =
          star (w z.2.2 z.1.2) * (star (u z.2.1 z.1.1) * f z.2 z.1)
        rw [star_mul, mul_assoc]))

end Wormholes

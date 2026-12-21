module

public import Wormholes.MatrixSlices

/-!
# Positivity of sliced Gram matrices and block compressions

Stacking a family of rectangular matrices gives a positive semidefinite
Gram matrix on the dependent sum of their row indices. Compressing each
block against a chosen vector also preserves positive semidefiniteness.
-/

@[expose] public noncomputable section

namespace Wormholes

open scoped ComplexOrder
open Matrix

variable {I K : Type*} {V : I → Type*}

/-- A family of rectangular matrices determines a positive semidefinite
matrix of pairwise Gram blocks. The row index types may be infinite. -/
theorem slice_gram_positive [Fintype K] (F : ∀ i, Matrix (V i) K ℂ) :
    (unslice (fun i j => F i * (F j)ᴴ)).PosSemidef := by
  let A : Matrix (Σ i, V i) K ℂ := fun x k => F x.1 x.2 k
  change (A * Aᴴ).PosSemidef
  exact Matrix.posSemidef_self_mul_conjTranspose A

/-- Compressing a positive semidefinite matrix against one vector in
each dependent block gives a positive semidefinite matrix. -/
theorem compress_slices [Fintype I] [∀ i, Fintype (V i)]
    {X : Matrix (Σ i, V i) (Σ i, V i) ℂ} (h : X.PosSemidef)
    (v : ∀ i, V i → ℂ) :
    (Matrix.of (fun i j => star (v i) ⬝ᵥ (slice X i j).mulVec (v j))).PosSemidef := by
  classical
  let C : Matrix (Σ i, V i) I ℂ :=
    fun a j => if a.1 = j then v a.1 a.2 else 0
  have hC : Cᴴ * X * C =
      Matrix.of (fun i j => star (v i) ⬝ᵥ (slice X i j).mulVec (v j)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [C, Fintype.sum_sigma,
      Matrix.mulVec, dotProduct, slice, Finset.mul_sum, Finset.sum_mul,
      apply_ite, ite_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [← hC]
  exact h.conjTranspose_mul_mul_same C

end Wormholes

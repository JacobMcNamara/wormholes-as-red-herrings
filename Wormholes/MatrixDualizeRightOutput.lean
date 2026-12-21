module

public import Mathlib

/-!
# Frobenius reciprocity in matrix entries

For a map to a tensor product, regard the second output index
as the index of a dual input. This is complex linear and preserves
the Hermitian trace pairing. When evaluating matrix coefficients,
conjugate the vector in the factor that passes to the dual.
-/

@[expose] public section

open Matrix

namespace Wormholes

/-- Move the second row index of a matrix to the columns. -/
def matrixDualizeRightOutput (X A V : Type*) : Matrix (A × V) X ℂ ≃ₗ[ℂ] Matrix A (X × V) ℂ where
  toFun M a xv := M (a, xv.2) xv.1
  invFun N av x := N av.1 (x, av.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The transpose of `matrixDualizeRightOutput` for the bilinear trace pairing. -/
def matrixDualizeRightOutputTranspose (X A V : Type*) : Matrix (X × V) A ℂ ≃ₗ[ℂ] Matrix X (A × V) ℂ where
  toFun N x av := N (x, av.2) av.1
  invFun M xv a := M xv.1 (a, xv.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matrixDualizeRightOutput_apply {X A V : Type*} (M : Matrix (A × V) X ℂ)
    (a : A) (x : X) (v : V) : matrixDualizeRightOutput X A V M a (x, v) = M (a, v) x := rfl

@[simp]
theorem matrixDualizeRightOutputTranspose_apply {X A V : Type*} (N : Matrix (X × V) A ℂ)
    (x : X) (a : A) (v : V) : matrixDualizeRightOutputTranspose X A V N x (a, v) = N (x, v) a := rfl

/-- A product vector on a product index type. -/
def productVector {A V : Type*} (a : A → ℂ) (v : V → ℂ) : A × V → ℂ :=
  fun av => a av.1 * v av.2

theorem matrixDualizeRightOutputTranspose_adjoint {X A V : Type*} (M : Matrix (A × V) X ℂ) :
    matrixDualizeRightOutputTranspose X A V (matrixDualizeRightOutput X A V M)ᴴ = Mᴴ := rfl

variable {X A V : Type*} [Fintype X] [Fintype A] [Fintype V]

/-- The two rearrangements of matrix indices are transposes for the bilinear trace pairing. -/
theorem matrixDualizeRightOutput_trace (M : Matrix (A × V) X ℂ) (N : Matrix (X × V) A ℂ) :
    ((matrixDualizeRightOutput X A V M) * N).trace = (M * (matrixDualizeRightOutputTranspose X A V N)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    matrixDualizeRightOutput_apply, matrixDualizeRightOutputTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

/-- Frobenius reciprocity preserves the Hermitian trace pairing. -/
theorem matrixDualizeRightOutput_pairing (M N : Matrix (A × V) X ℂ) :
    ((matrixDualizeRightOutput X A V M)ᴴ * matrixDualizeRightOutput X A V N).trace = (Mᴴ * N).trace := by
  rw [Matrix.trace_mul_comm, matrixDualizeRightOutput_trace, matrixDualizeRightOutputTranspose_adjoint,
    Matrix.trace_mul_comm]

/-- Conjugate the coordinates of the vector in the factor that passes to the dual. -/
theorem matrixDualizeRightOutput_vector (M : Matrix (A × V) X ℂ)
    (a : A → ℂ) (b : X → ℂ) (v : V → ℂ) :
    star (productVector a v) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (matrixDualizeRightOutput X A V M).mulVec (productVector b (star v)) := by
  simp only [dotProduct, Matrix.mulVec, productVector, Pi.star_apply,
    star_mul, Fintype.sum_prod_type, matrixDualizeRightOutput_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Wormholes

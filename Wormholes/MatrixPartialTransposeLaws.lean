module

public import Wormholes.MatrixPartialTranspose
public import Wormholes.MatrixHeadSwap
public import Wormholes.MatrixTrailing

/-!
# Partial transpose and matrix operations

Partial transpose takes 1 ⊗ M to M ⊗ 1, respects the adjoint,
and interchanges the two partial traces. We compute it on a product
in which the middle map exchanges two copies of the same factor.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Partial transpose moves an identity factor from the leading to the trailing position. -/
theorem matrixPartialTranspose_pad {X Y B : Type*} (m : Matrix Y X ℂ) :
    matrixPartialTranspose X Y B ((1 : Matrix B B ℂ) ⊗ₖ m) = m ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨y, b⟩ ⟨x, c⟩
  by_cases h : b = c <;> simp [matrixPartialTranspose, h, eq_comm]

/-- Use Frobenius reciprocity on both matrices to compute the partial
transpose of the product with the symmetry between them. -/
theorem matrixPartialTranspose_crossed {X Y B J : Type*} [Fintype B] [Fintype J]
    (f : Matrix (B × J) X ℂ) (g : Matrix (B × J) Y ℂ) :
    matrixPartialTranspose X Y B
      (((1 : Matrix B B ℂ) ⊗ₖ gᴴ) * matrixHeadSwap B B J *
        ((1 : Matrix B B ℂ) ⊗ₖ f)) =
      (matrixDualizeFirstOutput Y J B g)ᴴ * matrixDualizeFirstOutput X J B f := by
  ext ⟨y, b⟩ ⟨x, a⟩
  rw [matrixPartialTranspose_apply, Matrix.mul_apply]
  simp only [matrixHeadSwap_mul_right_apply]
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.mul_apply, matrixDualizeFirstOutput_apply,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Partial transpose exchanges the two partial traces. -/
theorem matrixPartialTranspose_close {X Y B : Type*} [Fintype B]
    (p : Matrix (B × Y) (B × X) ℂ) :
    matrixTrail X Y B (matrixPartialTranspose X Y B p) = matrixPartialTraceLeft X Y B p := rfl

/-- Partial transpose commutes with conjugate transpose. -/
theorem matrixPartialTranspose_dagger {X Y B : Type*} (p : Matrix (B × Y) (B × X) ℂ) :
    (matrixPartialTranspose X Y B p)ᴴ = matrixPartialTranspose Y X B pᴴ := rfl

end Wormholes

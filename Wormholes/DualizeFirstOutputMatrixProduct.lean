module

public import Wormholes.MatrixPartialTransposeProduct

/-!
# Precomposition by a partial transpose in matrix entries

The calculation exchanges the two copies of the leading index
and sums over one of them. Taking the remaining output index as
a dual input gives the product with the partial transpose.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- The matrix form of the composition identity for Frobenius reciprocity and partial transpose. -/
theorem matrixPartialTranspose_dualizeFirstOutput {B X Y J : Type*}
    [Fintype B] [Fintype Y] [Fintype J]
    (p : Matrix (B × Y) (B × X) ℂ) (g : Matrix (B × J) Y ℂ) :
    matrixDualizeFirstOutput X J B
      (matrixPartialTraceLeft X (B × J) B
        (matrixHeadSwap B B J * ((1 : Matrix B B ℂ) ⊗ₖ g) * p)) =
      matrixDualizeFirstOutput Y J B g * matrixPartialTranspose X Y B p := by
  ext j ⟨x, b⟩
  simp only [matrixDualizeFirstOutput_apply, matrixPartialTraceLeft_apply, Matrix.mul_assoc,
    matrixHeadSwap_mul_left_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, matrixDualizeFirstOutput_apply, matrixPartialTranspose_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

end Wormholes

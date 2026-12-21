module

public import Wormholes.MatrixDualizeFirstOutput

/-!
# Closing a trailing matrix factor

The trailing partial trace is adjoint to tensoring with an identity
matrix. It multiplies padded matrices by the size of the trailing
factor, and closes products of matrices with a moved leading index.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Sum over a common trailing row and column index. -/
def matrixTrail (X A V : Type*) [Fintype V] :
    Matrix (A × V) (X × V) ℂ →ₗ[ℂ] Matrix A X ℂ where
  toFun M a x := ∑ v, M (a, v) (x, v)
  map_add' M N := by
    ext a x
    change (∑ v, (M (a, v) (x, v) + N (a, v) (x, v))) =
      (∑ v, M (a, v) (x, v)) + ∑ v, N (a, v) (x, v)
    exact Finset.sum_add_distrib
  map_smul' c M := by
    ext a x
    change (∑ v, c * M (a, v) (x, v)) = c * ∑ v, M (a, v) (x, v)
    exact (Finset.mul_sum _ _ _).symm

@[simp]
theorem matrixTrail_apply {X A V : Type*} [Fintype V]
    (M : Matrix (A × V) (X × V) ℂ) (a : A) (x : X) :
    matrixTrail X A V M a x = ∑ v, M (a, v) (x, v) := rfl

/-- Trailing partial trace is adjoint to padding for the Hermitian trace pairing. -/
theorem matrixTrail_pairing {X A V : Type*} [Fintype X] [Fintype A] [Fintype V]
    (m : Matrix A X ℂ) (M : Matrix (A × V) (X × V) ℂ) :
    ((m ⊗ₖ (1 : Matrix V V ℂ))ᴴ * M).trace = (mᴴ * matrixTrail X A V M).trace := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    matrixTrail_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_comm

/-- Closing a padded matrix multiplies it by the number of trailing indices. -/
theorem matrixTrail_pad {X A V : Type*} [Fintype V] (m : Matrix A X ℂ) :
    matrixTrail X A V (m ⊗ₖ (1 : Matrix V V ℂ)) = (Fintype.card V : ℂ) • m := by
  ext a x
  simp [matrixTrail_apply, nsmul_eq_mul]

/-- Taking the partial trace over the dual input factor recovers the original dagger product. -/
theorem matrixTrail_leading {X A J V : Type*} [Fintype J] [Fintype V]
    (f : Matrix (V × J) X ℂ) (g : Matrix (V × J) A ℂ) :
    matrixTrail X A V ((matrixDualizeFirstOutput A J V g)ᴴ * matrixDualizeFirstOutput X J V f) = gᴴ * f := by
  ext a x
  simp only [matrixTrail_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixDualizeFirstOutput_apply, Fintype.sum_prod_type]

end Wormholes

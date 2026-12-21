module

public import Wormholes.MatrixDualizeFirstOutput
public import Wormholes.MatrixPartialTranspose

/-!
# Swapping two leading matrix factors

The head-swap permutation is unitary. Its insertion between two
amplified rectangular matrices realizes the crossed product after
closing the common leading factor.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Exchange two leading factors, keeping the last factor fixed. -/
def headSwapEquiv (B C X : Type*) : (C × (B × X)) ≃ (B × (C × X)) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The permutation matrix exchanging the two leading factors. -/
def matrixHeadSwap (B C X : Type*) : Matrix (C × (B × X)) (B × (C × X)) ℂ :=
  (1 : Matrix (B × (C × X)) (B × (C × X)) ℂ).submatrix (headSwapEquiv B C X) id

@[simp]
theorem matrixHeadSwap_mul_left_apply {B C X Y : Type*}
    [Fintype B] [Fintype C] [Fintype X]
    (M : Matrix (B × (C × X)) Y ℂ) (p : C × (B × X)) (y : Y) :
    (matrixHeadSwap B C X * M) p y = M (p.2.1, (p.1, p.2.2)) y := by
  have h := Matrix.one_submatrix_mul (headSwapEquiv B C X) (Equiv.refl _) M
  exact congrFun (congrFun h p) y

@[simp]
theorem matrixHeadSwap_mul_right_apply {B C X Y : Type*}
    [Fintype B] [Fintype C] [Fintype X]
    (M : Matrix Y (C × (B × X)) ℂ) (y : Y) (p : B × (C × X)) :
    (M * matrixHeadSwap B C X) y p = M y (p.2.1, (p.1, p.2.2)) := by
  have h := Matrix.mul_submatrix_one (headSwapEquiv B C X) id M
  exact congrFun (congrFun h y) p

/-- Reversing a head swap is its Hermitian adjoint. -/
@[simp]
theorem matrixHeadSwap_dagger (B C X : Type*) :
    (matrixHeadSwap B C X)ᴴ = matrixHeadSwap C B X := by
  ext ⟨b, c, x⟩ ⟨c', b', x'⟩
  simp [matrixHeadSwap, headSwapEquiv, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_left_comm, eq_comm]

/-- Swapping twice is the identity, also for empty factors. -/
@[simp]
theorem matrixHeadSwap_mul (B C X : Type*) [Fintype B] [Fintype C] [Fintype X] :
    matrixHeadSwap B C X * matrixHeadSwap C B X = 1 := by
  ext ⟨c, b, x⟩ ⟨c', b', x'⟩
  rw [matrixHeadSwap_mul_left_apply]
  rfl

/-- The crossed product is a closed composition of amplified arrows and head swaps. -/
theorem matrixCrossProduct_headSwap {B C X Y J : Type*}
    [Fintype B] [Fintype C] [Fintype X] [Fintype Y] [Fintype J]
    (f : Matrix (B × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ) :
    matrixCrossProduct f g = matrixPartialTraceLeft (B × X) (B × Y) C
      (matrixHeadSwap B C Y * ((1 : Matrix B B ℂ) ⊗ₖ gᴴ) *
        matrixHeadSwap B B J * ((1 : Matrix B B ℂ) ⊗ₖ f) * matrixHeadSwap C B X) := by
  ext ⟨b, y⟩ ⟨a, x⟩
  rw [matrixCrossProduct_apply, matrixPartialTraceLeft_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [matrixHeadSwap_mul_right_apply]
  simp only [Matrix.mul_assoc, matrixHeadSwap_mul_left_apply]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, matrixHeadSwap_mul_left_apply,
    Matrix.kronecker_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Wormholes

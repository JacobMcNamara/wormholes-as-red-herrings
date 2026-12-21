module

public import Wormholes.MatrixPartialTransposeBetween
public import Wormholes.MatrixHeadSwap

/-!
# Crossed products with distinct boundary factors

Amplifying two rectangular matrices and exchanging their leading
factors gives a crossed product. Closing the common internal factor
gives an ordinary Hermitian product.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- A crossed product whose two boundary factors may differ. -/
def matrixBiCrossed {A B X Y J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (f : Matrix (A × J) X ℂ) (g : Matrix (B × J) Y ℂ) :
    Matrix (A × Y) (B × X) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ gᴴ) * matrixHeadSwap B A J *
    ((1 : Matrix B B ℂ) ⊗ₖ f)

@[simp]
theorem matrixBiCrossed_apply {A B X Y J : Type*}
    [Fintype A] [Fintype B] [Fintype J]
    (f : Matrix (A × J) X ℂ) (g : Matrix (B × J) Y ℂ)
    (a : A) (y : Y) (b : B) (x : X) :
    matrixBiCrossed f g (a, y) (b, x) =
      ∑ j, star (g (b, j) y) * f (a, j) x := by
  unfold matrixBiCrossed
  rw [Matrix.mul_apply]
  simp only [matrixHeadSwap_mul_right_apply]
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Move the common internal factor to the front and close it. -/
def matrixBiInside {A B C X Y : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
    (p : Matrix (A × (C × Y)) (B × (C × X)) ℂ) :
    Matrix (A × Y) (B × X) ℂ :=
  matrixPartialTraceLeft (B × X) (A × Y) C
    (matrixHeadSwap A C Y * p * matrixHeadSwap C B X)

@[simp]
theorem matrixBiInside_apply {A B C X Y : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
    (p : Matrix (A × (C × Y)) (B × (C × X)) ℂ)
    (a : A) (y : Y) (b : B) (x : X) :
    matrixBiInside p (a, y) (b, x) = ∑ c, p (a, (c, y)) (b, (c, x)) := by
  simp only [matrixBiInside, matrixPartialTraceLeft_apply, matrixHeadSwap_mul_right_apply,
    matrixHeadSwap_mul_left_apply]

/-- Crossing a closed crossed product yields the Hermitian product of its crossings. -/
theorem matrixPartialTransposeBetween_product {A B C X Y J : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y] [Fintype J]
    (f : Matrix (A × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ) :
    matrixPartialTransposeBetween X Y A B (matrixBiInside (matrixBiCrossed f g)) =
      (matrixPartialTransposeBetween Y J B C g)ᴴ * matrixPartialTransposeBetween X J A C f := by
  ext ⟨y, b⟩ ⟨x, a⟩
  simp only [matrixPartialTransposeBetween_apply, matrixBiInside_apply, matrixBiCrossed_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Wormholes

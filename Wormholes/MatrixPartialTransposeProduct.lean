module

public import Wormholes.MatrixPartialTransposeLaws

/-!
# Products of partial transposes

Tensor two matrices with an identity and exchange the first two
tensor factors between the two maps. A partial trace followed
by a partial transpose expresses the result as a product of two
partial transposes, one of them adjointed.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Amplify two matrices and exchange their leading factors between them. -/
def matrixCrossed {B X Y J : Type*} [Fintype B] [Fintype J]
    (f : Matrix (B × J) X ℂ) (g : Matrix (B × J) Y ℂ) :
    Matrix (B × Y) (B × X) ℂ :=
  ((1 : Matrix B B ℂ) ⊗ₖ gᴴ) * matrixHeadSwap B B J * ((1 : Matrix B B ℂ) ⊗ₖ f)

/-- Trace over the inner factor while retaining the outer factor. -/
def matrixInside {B X Y C : Type*}
    [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
    (p : Matrix (B × (C × Y)) (B × (C × X)) ℂ) :
    Matrix (B × Y) (B × X) ℂ :=
  matrixPartialTraceLeft (B × X) (B × Y) C
    (matrixHeadSwap B C Y * p * matrixHeadSwap C B X)

/-- Closing an amplified crossed product gives the entrywise crossed contraction. -/
theorem matrixInside_crossed {B C X Y J : Type*}
    [Fintype B] [Fintype C] [Fintype X] [Fintype Y] [Fintype J]
    (f : Matrix (B × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ) :
    matrixInside (matrixCrossed f g) = matrixCrossProduct f g := by
  simpa only [matrixInside, matrixCrossed, Matrix.mul_assoc] using
    (matrixCrossProduct_headSwap f g).symm

/-- Express the product of two partial transposes by a symmetry and partial trace. -/
theorem matrixPartialTranspose_product {B X Y J : Type*}
    [Fintype B] [Fintype X] [Fintype Y] [Fintype J]
    (p : Matrix (B × J) (B × X) ℂ) (q : Matrix (B × J) (B × Y) ℂ) :
    matrixPartialTranspose X Y B (matrixInside (matrixCrossed p q)) =
      (matrixPartialTranspose Y J B q)ᴴ * matrixPartialTranspose X J B p := by
  rw [matrixInside_crossed, ← dualizeOutputIndex_close p q]
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [matrixPartialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dualizeOutputIndex_apply, Fintype.sum_prod_type, matrixPartialTranspose_apply]
  exact Finset.sum_comm

end Wormholes

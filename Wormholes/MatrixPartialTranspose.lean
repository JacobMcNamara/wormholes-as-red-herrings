module

public import Wormholes.MatrixDualizeFirstOutput

/-!
# Partial transpose of a matrix

Use the convention Mᵗ_{(y,b),(x,c)} = M_{(c,y),(b,x)}.
There is no complex conjugation or sign in this definition.
The statistics sign enters separately in the comparison with
the symmetry in 𝒞_BU^fd.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Partial transpose in the factor indexed by B. Place this factor last in each pair. -/
def matrixPartialTranspose (X Y B : Type*) (p : Matrix (B × Y) (B × X) ℂ) :
    Matrix (Y × B) (X × B) ℂ :=
  fun yb xc => p (xc.2, yb.1) (yb.2, xc.1)

@[simp]
theorem matrixPartialTranspose_apply {X Y B : Type*} (p : Matrix (B × Y) (B × X) ℂ)
    (y : Y) (b : B) (x : X) (c : B) :
    matrixPartialTranspose X Y B p (y, b) (x, c) = p (c, y) (b, x) := rfl

/-- Partial transpose preserves the Hermitian trace pairing. -/
theorem matrixPartialTranspose_pairing {X Y B : Type*} [Fintype X] [Fintype Y] [Fintype B]
    (p q : Matrix (B × Y) (B × X) ℂ) :
    ((matrixPartialTranspose X Y B p)ᴴ * matrixPartialTranspose X Y B q).trace = (pᴴ * q).trace := by
  let e : ((X × B) × (Y × B)) ≃ ((B × X) × (B × Y)) :=
    { toFun := fun z => ((z.2.2, z.1.1), (z.1.2, z.2.1))
      invFun := fun z => ((z.1.2, z.2.1), (z.2.2, z.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixPartialTranspose, Fintype.sum_prod_type] using
    (Fintype.sum_equiv e
      (fun z => star (matrixPartialTranspose X Y B p z.2 z.1) * matrixPartialTranspose X Y B q z.2 z.1)
      (fun z => star (p z.2 z.1) * q z.2 z.1) (fun _ => rfl))

/-- Move a leading output index past a leading input index. -/
def dualizeOutputIndex (X J B C : Type*) (f : Matrix (B × J) (C × X) ℂ) :
    Matrix J (C × (X × B)) ℂ :=
  fun j cxb => f (cxb.2.2, j) (cxb.1, cxb.2.1)

@[simp]
theorem dualizeOutputIndex_apply {X J B C : Type*} (f : Matrix (B × J) (C × X) ℂ)
    (j : J) (c : C) (x : X) (b : B) :
    dualizeOutputIndex X J B C f j (c, (x, b)) = f (b, j) (c, x) := rfl

/-- Contract the internal indices while crossing the two boundary indices. -/
def matrixCrossProduct {B C X Y J : Type*} [Fintype C] [Fintype J]
    (f : Matrix (B × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ) :
    Matrix (B × Y) (B × X) ℂ :=
  fun byx ax => ∑ c, ∑ j, star (g (ax.1, j) (c, byx.2)) * f (byx.1, j) (c, ax.2)

@[simp]
theorem matrixCrossProduct_apply {B C X Y J : Type*} [Fintype C] [Fintype J]
    (f : Matrix (B × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ)
    (b : B) (y : Y) (a : B) (x : X) :
    matrixCrossProduct f g (b, y) (a, x) =
      ∑ c, ∑ j, star (g (a, j) (c, y)) * f (b, j) (c, x) := rfl

/-- After dualizing one output index in each matrix, the partial trace
over C of the product gives the crossed contraction. -/
theorem dualizeOutputIndex_close {B C X Y J : Type*} [Fintype C] [Fintype J]
    (f : Matrix (B × J) (C × X) ℂ) (g : Matrix (B × J) (C × Y) ℂ) :
    matrixPartialTraceLeft (X × B) (Y × B) C
      ((dualizeOutputIndex Y J B C g)ᴴ * dualizeOutputIndex X J B C f) =
      matrixPartialTranspose X Y B (matrixCrossProduct f g) := by
  ext ⟨y, b⟩ ⟨x, a⟩
  simp only [matrixPartialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dualizeOutputIndex_apply, matrixPartialTranspose_apply, matrixCrossProduct_apply]

end Wormholes

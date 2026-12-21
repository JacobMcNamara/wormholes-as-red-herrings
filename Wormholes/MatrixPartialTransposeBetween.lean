module

public import Wormholes.MatrixDualizeFirstOutput

/-!
# Partial transpose with different index sets

For a matrix with rows indexed by A × Y and columns by B × X,
the partial transpose has rows indexed by Y × B and columns by X × A.
It preserves the Hermitian trace pairing and commutes with the
adjoint. When A = B and X = Y it preserves the identity.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Move distinct leading boundary indices across the two ends of a matrix. -/
def matrixPartialTransposeBetween (X Y A B : Type*) (m : Matrix (A × Y) (B × X) ℂ) :
    Matrix (Y × B) (X × A) ℂ :=
  fun yb xa => m (xa.2, yb.1) (yb.2, xa.1)

@[simp]
theorem matrixPartialTransposeBetween_apply {X Y A B : Type*} (m : Matrix (A × Y) (B × X) ℂ)
    (y : Y) (b : B) (x : X) (a : A) :
    matrixPartialTransposeBetween X Y A B m (y, b) (x, a) = m (a, y) (b, x) := rfl

/-- Partial transpose preserves the Hermitian trace pairing. -/
theorem matrixPartialTransposeBetween_pairing {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (m n : Matrix (A × Y) (B × X) ℂ) :
    ((matrixPartialTransposeBetween X Y A B m)ᴴ * matrixPartialTransposeBetween X Y A B n).trace = (mᴴ * n).trace := by
  let e : ((X × A) × (Y × B)) ≃ ((B × X) × (A × Y)) :=
    { toFun := fun z => ((z.2.2, z.1.1), (z.1.2, z.2.1))
      invFun := fun z => ((z.1.2, z.2.1), (z.2.2, z.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixPartialTransposeBetween, Fintype.sum_prod_type] using
    (Fintype.sum_equiv e
      (fun z => star (matrixPartialTransposeBetween X Y A B m z.2 z.1) *
        matrixPartialTransposeBetween X Y A B n z.2 z.1)
      (fun z => star (m z.2 z.1) * n z.2 z.1) (fun _ => rfl))

/-- The adjoint exchanges both ordinary and boundary index types. -/
theorem matrixPartialTransposeBetween_dagger {X Y A B : Type*} (m : Matrix (A × Y) (B × X) ℂ) :
    (matrixPartialTransposeBetween X Y A B m)ᴴ = matrixPartialTransposeBetween Y X B A mᴴ := rfl

/-- Partial transpose with equal index sets preserves the identity matrix. -/
theorem matrixPartialTransposeBetween_id (X A : Type*) :
    matrixPartialTransposeBetween X X A A (1 : Matrix (A × X) (A × X) ℂ) = 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [matrixPartialTransposeBetween_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y <;> by_cases hab : a = b <;> simp [hxy, hab, eq_comm]

end Wormholes

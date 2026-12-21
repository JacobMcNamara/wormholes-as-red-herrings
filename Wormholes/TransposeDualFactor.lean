module

public import Wormholes.MatrixPartialTranspose

/-!
# Moving the leading factor of a dual probe

Reassociate the output factors, move the first factor to the input,
and multiply by its parity. This preserves the Hermitian trace pairing
and has the corresponding product-probe identity.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Reassociate and move a leading output factor, including its parity scalar. -/
def transposeDualFactor (B I J : Type*) (e : ℂ) (M : Matrix ((B × I) × B) J ℂ) :
    Matrix (I × B) (J × B) ℂ :=
  e • matrixDualizeFirstOutput J (I × B) B
    (M.submatrix (Equiv.prodAssoc B I B).symm id)

@[simp]
theorem transposeDualFactor_apply (B I J : Type*) (e : ℂ)
    (M : Matrix ((B × I) × B) J ℂ) (i : I) (a : B) (j : J) (b : B) :
    transposeDualFactor B I J e M (i, a) (j, b) = e * M ((b, i), a) j := rfl

/-- A parity-scaled dual probe move preserves the Hermitian trace pairing. -/
theorem transposeDualFactor_pairing (B I J : Type*) [Fintype B] [Fintype I] [Fintype J]
    (e : ℂ) (he : e ^ 2 = 1) (M N : Matrix ((B × I) × B) J ℂ) :
    ((transposeDualFactor B I J e M)ᴴ * transposeDualFactor B I J e N).trace = (Mᴴ * N).trace := by
  have hr : star e = e := by
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp
  unfold transposeDualFactor
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hr, ← pow_two, he, one_smul, matrixDualizeFirstOutput_pairing,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- Moving the leading probe conjugates it and preserves the parity scalar. -/
theorem transposeDualFactor_vector (B I J : Type*) [Fintype B] [Fintype I] [Fintype J]
    (e : ℂ) (he : e ^ 2 = 1) (M : Matrix ((B × I) × B) J ℂ)
    (a : I × B → ℂ) (b : J → ℂ) (w : B → ℂ) :
    star (e • ((productVector w a) ∘ (Equiv.prodAssoc B I B))) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (transposeDualFactor B I J e M).mulVec (productVector b (star w)) := by
  have hr : star e = e := by
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp
  have hreindex :
      star ((productVector w a) ∘ (Equiv.prodAssoc B I B)) ⬝ᵥ M.mulVec b =
        star (productVector w a) ⬝ᵥ
          (M.submatrix (Equiv.prodAssoc B I B).symm id).mulVec b := by
    exact ((Equiv.prodAssoc B I B).symm.sum_comp
      (fun z => star ((productVector w a) ((Equiv.prodAssoc B I B) z)) *
        M.mulVec b z)).symm
  rw [star_smul, smul_dotProduct, hr, hreindex, matrixDualizeFirstOutput_vector,
    transposeDualFactor, Matrix.smul_mulVec, dotProduct_smul]

/-- Moving the adjoint of a leading rotation gives the crossed adjoint matrix. -/
theorem transposeDualFactor_leading (B I J : Type*) (e : ℂ)
    (p : Matrix (B × J) (B × I) ℂ) :
    transposeDualFactor B I J e (matrixDualizeFirstOutput (B × I) J B p)ᴴ =
      e • matrixPartialTranspose J I B pᴴ := rfl

end Wormholes

module

public import Wormholes.InsertedBasisVectors
public import Wormholes.WordHeadSwap

/-!
# The exchange sign of two positive probes
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical

namespace Wormholes

open scoped Kronecker
variable (e : ℂ) (he : e^2 = 1) (d a n : ℕ)

def twoFactorVector (k l : Fin d) (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) :=
  mixedInsertVector e d a (n+1) (Pi.single k 1)
    (mixedInsertVector e d a n (Pi.single l 1) p)

abbrev frontMatrix := gradedWord e d (n+2) (Equiv.swap 0 1) ⊗ₖ
    (1 : Matrix (PowerBasisIndex d a) (PowerBasisIndex d a) ℂ)

include he in
theorem frontMatrix_mul (k l : Fin d) (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) :
    (frontMatrix e d a n).mulVec (twoFactorVector e d a n k l p) =
      e • twoFactorVector e d a n l k p := by
  have h : gradedWord e d (n+2) (Equiv.swap 0 1) =
      e • wordMatrix d (n+2) (Equiv.swap 0 1) := by
    have hs : permSign (Equiv.swap (0 : Fin (n+2)) 1) = -1 := by
      simpa using permSign_swap_first (0 : Fin (n+1))
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> norm_num [gradedWord, hs]
  funext ⟨x,y⟩
  simp only [frontMatrix, h, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul, wordMatrix, Pi.smul_apply]
  obtain ⟨⟨i,j,z⟩,rfl⟩ := (twoCons d n).surjective x
  rw [twoCons_swap, show headSwapEquiv (Fin d) (Fin d) (Fin n → Fin d) (i,j,z) = (j,i,z) from rfl]
  simp only [twoCons_apply, twoFactorVector, mixedInsertVector_apply]
  ring

include he in
theorem frontMatrix_pair (k l : Fin d) (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ)
    (q : PowerBasisIndex d (n+2) × PowerBasisIndex d a → ℂ) :
    star (twoFactorVector e d a n k l p) ⬝ᵥ (frontMatrix e d a n).mulVec q =
      e * (star (twoFactorVector e d a n l k p) ⬝ᵥ q) := by
  have hd : (frontMatrix e d a n)ᴴ = frontMatrix e d a n := by
    simp [frontMatrix, Matrix.conjTranspose_kronecker, gradedWord_adjoint]
  have hr : star e = e := by rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp
  rw [Matrix.dotProduct_mulVec, ← hd, ← Matrix.star_mulVec,
    frontMatrix_mul e he, star_smul, hr, smul_dotProduct, smul_eq_mul]

end Wormholes

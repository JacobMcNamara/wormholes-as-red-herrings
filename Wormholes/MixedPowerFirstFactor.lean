module

public import Wormholes.MixedPowerTranspose

/-!
# A signed row of the inverse exchange computes the moved entry
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

theorem mixedPower_firstFactor_entry (e : ℂ) (he : e ^ 2 = 1) (d a b n : ℕ)
    {C : Type*} (M : Matrix (PowerBasisIndex d (n+1+b)) C ℂ)
    (x : PowerBasisIndex d n) (r : PowerBasisIndex d b) (i : Fin d) (c : C) :
    e ^ ((b+1)*a) * ((firstFactorSwap e d b n)ᴴ * M)
      (wordAppend d (b+1) n (Fin.cons i r,x)) c =
    e ^ (a+b) * (e ^ (b*a) * M (wordAppend d b (n+1) (r,Fin.cons i x)) c) := by
  have hs : starRingEnd ℂ e = e := by
    rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, firstFactorSwap_apply, apply_ite (starRingEnd ℂ), ite_mul, hs]
  rw [add_mul, one_mul, pow_add, pow_add]
  ring


end Wormholes

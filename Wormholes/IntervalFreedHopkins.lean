module

public import Wormholes.IntervalRhoIdentities
public import Wormholes.IntervalNormalPin
public import Wormholes.SplitPinLabels

/-!
# Freed–Hopkins duality and double comparison in signed coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

/-- In the direction of Freed–Hopkins (4.9), h goes from the opposite
to the dual. Cancel the double opposite using its specified comparison. -/
def fh (A : SignedPoints) : normalOps.Iso A.bar A.dual :=
  normalOps.comp (inverseDualIso (A := A.bar.bar) (B := A) (Signed.inv (doubleConjugation A))) (hermitian A.bar)

theorem fh_eq (A : SignedPoints) : fh A = Signed.twist A.pt := by
  apply Signed.ext
  · rfl
  · funext i
    change (A.normalSign i * A.normalSign i * (1 : ℤˣ)⁻¹) * -1 = -1
    simp [Int.units_mul_self]

/-- Proposition 4.8 with β and the dual written on signed arrows.
The twice-flipped flags have the same underlying point type. -/
theorem fh_hermitian (A : SignedPoints) :
    normalBarIso (A := A.dual.dual) (B := A.bar.dual)
      (dualArrow (A := A.bar) (B := A.dual) (fh A)) = fh A := by
  rw [fh_eq]
  apply Signed.ext
  · rfl
  · funext i
    change -1 * (-1 * A.normalSign i) * (-1 * A.normalSign i) * (A.normalSign i * (-1 * A.normalSign i) *
      -1)⁻¹ = -1
    simp [Int.units_mul_self]

theorem barLabel_twice (u : normalOps.Iso A B) :
    normalOps.comp (normalBarIso (normalBarIso u)) (normalOps.double A) =
      normalOps.comp (normalOps.double B) u := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * B.normalSign (u.pointEquiv i) * (A.normalSign i * B.normalSign (u.pointEquiv i)
      * u.weight i) * 1 = 1 * u.weight i
    rw [← mul_assoc (A.normalSign i * B.normalSign (u.pointEquiv i)),Int.units_mul_self,one_mul,mul_one]

theorem barLabel_double (A : SignedPoints) :
    normalBarIso (normalOps.double A) = normalOps.double A.bar := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * A.normalSign i * 1 = 1
    rw [Int.units_mul_self,one_mul]

end Wormholes.PinPair.IntervalModel.NormalConjugation

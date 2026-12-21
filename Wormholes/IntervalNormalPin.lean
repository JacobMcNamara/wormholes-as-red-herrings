module

public import Wormholes.IntervalNormalKetIdentities
public import Wormholes.SplitPinCoordinates
public import Wormholes.StabilizedMaps

/-!
# Signed conjugation in the split Pin⁻ extension
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

open SplitPinExtension PointFrames

/-- The isomorphism on one named point written in the split extension. -/
def splitLabel (u : normalOps.Iso A B) (i : A.pt) : Split :=
  label (atPt A i) (atPt B (u.pointEquiv i)) (u.weight i)

theorem splitLabel_comp (v : normalOps.Iso B C) (u : normalOps.Iso A B) (i : A.pt) :
    splitLabel (normalOps.comp v u) i = splitLabel v (u.pointEquiv i) * splitLabel u i :=
  label_comp _ _ _ _ _

theorem splitLabel_bar (u : normalOps.Iso A B) (i : A.pt) :
    splitLabel (normalBarIso u) i = splitLabel u i := by
  change label (atPt A.bar i) (atPt B.bar (u.pointEquiv i)) (A.normalSign i * B.normalSign (u.pointEquiv i)
    * u.weight i) = _
  erw [atPt_bar,atPt_bar,← dFlag_at A i,← dFlag_at B (u.pointEquiv i),label_bar]
  rfl

theorem splitLabel_dual (u : normalOps.Iso A B) (i : A.pt) :
    splitLabel (A := A.dual) (B := B.dual) (inverseDualIso (A := A) (B := B) u) i = splitLabel u i := by
  change label (atPt A.dual i) (atPt B.dual (u.pointEquiv i)) (A.normalSign i * B.normalSign (u.pointEquiv
    i) * u.weight i) = _
  erw [atPt_dual,atPt_dual,← dFlag_at A i,← dFlag_at B (u.pointEquiv i),label_dual]
  rfl

theorem splitLabel_spin (A : SignedPoints) (i : A.pt) :
    splitLabel (normalOps.twist A) i = incl deckH := label_twist _

theorem splitLabel_double (A : SignedPoints) (i : A.pt) :
    splitLabel (normalOps.double A) i = 1 := by
  change label (atPt A i) (atPt A.bar.bar i) 1 = 1
  erw [atPt_bar,atPt_bar,PinPoint.bar_bar,label_identity]

theorem splitLabel_reflection (A : SignedPoints) (i : A.pt) :
    splitLabel (A := A.bar) (B := A) (𝓡 A) i = SplitPinExtension.reversal := by
  change label (atPt A.bar i) (atPt A i) 1 = SplitPinExtension.reversal
  erw [atPt_bar,label_reflect]

/-- Split reversal squares to one. The spin lift remains nontrivial
on each nonempty boundary, including a single marked point. -/
theorem splitLabel_squares (A : SignedPoints) (i : A.pt) :
    (splitLabel (A := A.bar) (B := A) (𝓡 A) i) ^ 2 =
      splitLabel (normalOps.double A) i ∧
    splitLabel (normalOps.twist A) i ≠ splitLabel (normalOps.double A) i := by
  erw [splitLabel_reflection,splitLabel_spin,splitLabel_double,reversal_pow_two]
  exact ⟨rfl,fun h => deckH_ne_one (incl_injective (h.trans (map_one incl).symm))⟩

end Wormholes.PinPair.IntervalModel.NormalConjugation

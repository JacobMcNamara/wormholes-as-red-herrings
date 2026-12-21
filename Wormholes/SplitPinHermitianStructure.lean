module

public import Wormholes.IntervalFreedHopkins

/-! # The Hermitian structure as a split reflection of both axes -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms SplitPinExtension PointFrames

/-- The sign of the combined reflection in a frame with flags `p.negativeGauge`, `p.negativeNormal`. -/
theorem fh_point_label (p : PinPoint.Point) :
    label (PinPoint.bar p) (PinPoint.dual p) (-1) =
      (if p.negativeGauge ^^ p.negativeNormal then incl deckH else 1) * (SplitPinExtension.reversal * incl
        normal) := by
  rcases p with ⟨x, d⟩
  revert x d
  decide

/-- The Freed–Hopkins Hermitian structure is the combined split reflection, with its
central sign determined by the two frame flags. -/
theorem splitLabel_fh (A : SignedPoints) (i : A.pt) :
    splitLabel (A := A.bar) (B := A.dual) (fh A) i =
      (if (atPt A i).negativeGauge ^^ (atPt A i).negativeNormal then incl deckH else 1) *
        (SplitPinExtension.reversal * incl normal) := by
  rw [fh_eq]
  change label (atPt A.bar i) (atPt A.dual i) (-1) = _
  rw [atPt_bar, atPt_dual]
  exact fh_point_label (atPt A i)

/-- The central sign in the chosen frame does not change the square. -/
theorem splitLabel_fh_sq (A : SignedPoints) (i : A.pt) :
    (splitLabel (A := A.bar) (B := A.dual) (fh A) i) ^ 2 = 1 := by
  rw [splitLabel_fh]
  split_ifs
  · have h : (incl deckH * (SplitPinExtension.reversal * incl normal)) ^ 2 = 1 := by decide
    exact h
  · simpa only [one_mul] using reversal_normal_sq

/-- Both the normal and the auxiliary axis are reversed. -/
theorem splitProject_fh (A : SignedPoints) (i : A.pt) :
    splitProject (splitLabel (A := A.bar) (B := A.dual) (fh A) i) = (true, true) := by
  rw [fh_eq]
  change splitProject (label (atPt A.bar i) (atPt A.dual i) (-1)) = _
  rw [atPt_bar, atPt_dual, splitProject_label]
  change ((atPt A i).negativeNormal ^^ !(atPt A i).negativeNormal, !(atPt A i).negativeGauge ^^
    (atPt A i).negativeGauge) = _
  cases (atPt A i).negativeGauge <;> cases (atPt A i).negativeNormal <;> rfl

end Wormholes.PinPair.IntervalModel.NormalConjugation

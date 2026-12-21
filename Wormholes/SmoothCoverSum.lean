module

public import Wormholes.SmoothCoverSumBase
public import Wormholes.SmoothCoverSumSection
public import Wormholes.SmoothFrameTransport

/-! # Disjoint unions of principal frame coverings and their axes -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open PinPoint.Stable

namespace FrameAxes

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [MulAction FrameLifts E] [MulAction FrameLifts E']

/-- The two continuous axis assignments combine on the disjoint union,
using Mathlib's componentwise action on `Sum`. -/
def sum (frameAxes : FrameAxes E) (frameAxes' : FrameAxes E') : FrameAxes (E ⊕ E') where
  axis := Sum.elim frameAxes.axis frameAxes'.axis
  cont := frameAxes.cont.sumElim frameAxes'.cont
  equiv q z := by
    cases z with
    | inl z => exact frameAxes.equiv q z
    | inr z => exact frameAxes'.equiv q z

@[simp] theorem sum_axis_inl (frameAxes : FrameAxes E) (frameAxes' : FrameAxes E') (z : E) :
    (frameAxes.sum frameAxes').axis (Sum.inl z) = frameAxes.axis z := rfl

@[simp] theorem sum_axis_inr (frameAxes : FrameAxes E) (frameAxes' : FrameAxes E') (z : E') :
    (frameAxes.sum frameAxes').axis (Sum.inr z) = frameAxes'.axis z := rfl

end FrameAxes

end Wormholes.SmoothOne

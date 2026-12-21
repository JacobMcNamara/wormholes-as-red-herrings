module

public import Wormholes.SmoothFamilyCoverBase
public import Wormholes.SmoothFrameTransport

/-! # Frame axes on the slices of a principal family covering -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open PinPoint.Stable

namespace FrameAxes

variable {E T M : Type*} [TopologicalSpace E] [TopologicalSpace T]
  [TopologicalSpace M] [MulAction FrameLifts E] {p : E → T × M}

/-- Restrict the axis assignment to a fixed family parameter, using the
induced action only as a local instance. -/
def slice (frameAxes : FrameAxes E) (hp : IsQuotientCoveringMap p FrameLifts) (t : T) :
    letI := sliceAction hp t
    FrameAxes {z : E // (p z).1 = t} := by
  letI := sliceAction hp t
  exact
    { axis := fun z => frameAxes.axis z.val
      cont := frameAxes.cont.comp continuous_subtype_val
      equiv := fun q z => frameAxes.equiv q z.val }

@[simp] theorem slice_axis (frameAxes : FrameAxes E) (hp : IsQuotientCoveringMap p FrameLifts)
    (t : T) (z : {z : E // (p z).1 = t}) :
    letI := sliceAction hp t
    (frameAxes.slice hp t).axis z = frameAxes.axis z.val := rfl

end FrameAxes

end Wormholes.SmoothOne

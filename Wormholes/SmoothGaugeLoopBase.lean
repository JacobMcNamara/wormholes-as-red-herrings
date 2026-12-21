module

public import Wormholes.SmoothEncodingCircles

/-! # The second arc transport after normalizing the first arc lift -/

public section

namespace Wormholes.SmoothOne.ChartArc

open PinPoint.Stable

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction FrameLifts E] {π : E → M} (hp : IsQuotientCoveringMap π FrameLifts)

theorem frameTransport_loop_second (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (s : π ⁻¹' {a.left}) :
    frameTransport hp (a.loopPath b hab hba) s s =
      frameTransport hp b.traverse
        ⟨(hp.isCoveringMap.monodromy (.mk a.traverse) s).val,
          (hp.isCoveringMap.monodromy (.mk a.traverse) s).property.trans hab⟩
        ⟨s.val, s.property.trans hba.symm⟩ := by
  let t := hp.isCoveringMap.monodromy (.mk a.traverse) s
  have ht : frameTransport hp a.traverse s t = 1 := by
    rw [frameTransport_eq_iff]
    simp only [inv_one, frameRelabel_one]
    rfl
  rw [loopPath, frameTransport_trans hp _ _ s t s, ht, mul_one, frameTransport_cast]

end Wormholes.SmoothOne.ChartArc

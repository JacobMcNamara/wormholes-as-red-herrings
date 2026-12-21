module

public import Wormholes.SmoothGaugeArc
public import Wormholes.SmoothFrameBoundary

/-! # Matching marked principal coverings on an interval component -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Classified

open Set Topology PinPoint.Stable PinPair PinPair.Stable

variable {M E H : Type*} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
  {π : E → M} {ρ : H → M}

/-- Equality of the endpoint transports gives a gauge on an interval
component that matches every boundary lift in that component. -/
theorem segment_gauge (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    {B : Set M} (h : Classified B) {u : Reference h} {m : Ends B}
    {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H} (l : BoundaryLifts π frameAxes₁ u m)
      (r : BoundaryLifts ρ frameAxes₂ u m)
    (he : h.qAt hp l.lift = h.qAt hq r.lift) (x : B) :
    ∃ g : GaugeOn π ρ frameAxes₁ frameAxes₂ (connectedComponent x.val),
      ∀ (y : B) (hy : π (l.lift y).val ∈ connectedComponent x.val),
        g.map ⟨(l.lift y).val, hy⟩ = (r.lift y).val := by
  let s : π ⁻¹' {(h.arc x).left} :=
    ⟨(l.lift x).val, (l.lift x).property.trans (h.arc_left x).symm⟩
  let s' : ρ ⁻¹' {(h.arc x).left} :=
    ⟨(r.lift x).val, (r.lift x).property.trans (h.arc_left x).symm⟩
  let t : π ⁻¹' {(h.arc x).right} :=
    ⟨(l.lift (h.mate x)).val, (l.lift (h.mate x)).property.trans (h.arc_right x).symm⟩
  let t' : ρ ⁻¹' {(h.arc x).right} :=
    ⟨(r.lift (h.mate x)).val, (r.lift (h.mate x)).property.trans (h.arc_right x).symm⟩
  have ha : frameAxes₁.axis s.val = frameAxes₂.axis s'.val := (l.axes x).trans (r.axes x).symm
  have ht : frameTransport hp (h.arc x).traverse s t =
      frameTransport hq (h.arc x).traverse s' t' := by
    simpa only [qAt, travel, frameTransport_cast] using congrFun he x
  obtain ⟨g, hs, ht'⟩ := (h.arc x).gauge hp hq s s' t t' ha ht
  rw [← h.arc_range x]
  refine ⟨g, ?_⟩
  intro y hy
  have hyc : y.val ∈ connectedComponent x.val := by
    have hbase : π (l.lift y).val = y.val := (l.lift y).property
    simpa only [hbase, h.arc_range] using hy
  have hyEnds : y = x ∨ y = h.mate x := by
    have hyb : y.val ∈ connectedComponent x.val ∩ B := ⟨hyc, y.property⟩
    rw [h.arc_boundary x, h.arc_right x, Set.mem_insert_iff, Set.mem_singleton_iff] at hyb
    exact hyb.imp Subtype.ext Subtype.ext
  rcases hyEnds with rfl | rfl
  · exact hs hy
  · exact ht' hy

end Wormholes.SmoothOne.Classified

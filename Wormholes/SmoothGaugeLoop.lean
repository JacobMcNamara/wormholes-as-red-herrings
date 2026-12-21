module

public import Wormholes.SmoothGaugeLoopBase
public import Wormholes.SmoothGaugeLoopAxes
public import Wormholes.SmoothGaugeArc
public import Wormholes.SmoothGaugeLoopGlue

/-! # Equal circle codes give a gauge on the closed component -/

public section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {M E H : Type*} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
  {π : E → M} {ρ : H → M}
  (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
  (frameAxes₁ : FrameAxes E) (frameAxes₂ : FrameAxes H)

namespace ChartArc

/-- Gauges on opposite arcs glue when their full loop transports agree. -/
theorem gauge_loop (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) (s' : ρ ⁻¹' {a.left})
    (ha : frameAxes₁.axis s.val = frameAxes₂.axis s'.val)
    (he : frameTransport hp (a.loopPath b hab hba) s s =
      frameTransport hq (a.loopPath b hab hba) s' s') :
    Nonempty (GaugeOn π ρ frameAxes₁ frameAxes₂ (Set.range a.path ∪ Set.range b.path)) := by
  let t := hp.isCoveringMap.monodromy (.mk a.traverse) s
  let t' := hq.isCoveringMap.monodromy (.mk a.traverse) s'
  have ht : frameTransport hp a.traverse s t = frameTransport hq a.traverse s' t' := by
    rw [frameTransport_monodromy, frameTransport_monodromy]
  obtain ⟨g, gl, gr⟩ := a.gauge hp hq s s' t t' ha ht
  let u : π ⁻¹' {b.left} := ⟨t.val, t.property.trans hab⟩
  let u' : ρ ⁻¹' {b.left} := ⟨t'.val, t'.property.trans hab⟩
  let v : π ⁻¹' {b.right} := ⟨s.val, s.property.trans hba.symm⟩
  let v' : ρ ⁻¹' {b.right} := ⟨s'.val, s'.property.trans hba.symm⟩
  have hu : frameAxes₁.axis u.val = frameAxes₂.axis u'.val := by
    change frameAxes₁.axis (hp.isCoveringMap.monodromy (.mk a.traverse) s).val =
      frameAxes₂.axis (hq.isCoveringMap.monodromy (.mk a.traverse) s').val
    rw [frameAxes_monodromy hp frameAxes₁ a.traverse s, frameAxes_monodromy hq frameAxes₂ a.traverse s']
    exact ha
  have hb : frameTransport hp b.traverse u v = frameTransport hq b.traverse u' v' := by
    simpa only [a.frameTransport_loop_second hp b hab hba s,
      a.frameTransport_loop_second hq b hab hba s'] using he
  obtain ⟨g', gl', gr'⟩ := b.gauge hp hq u u' v v' hu hb
  exact a.gauge_union hp b hab hba hi g g' s t
    (fun hsA hsB => (gl hsA).trans (gr' hsB).symm)
    (fun htA htB => (gr htA).trans (gl' htB).symm)

end ChartArc

namespace ClosedPart

include hp hq in
/-- A closed component's code completely determines its marked-axis gauge
class among principal quaternion covers of the same base. -/
theorem gauge {B : Set M} (h : Classified B) (c : ClosedPart B)
    (he : ClosedPart.code π c = ClosedPart.code ρ c) :
    Nonempty (GaugeOn π ρ frameAxes₁ frameAxes₂ c.points) := by
  obtain ⟨a, b, hab, hba, hi, hc, _⟩ := c.is_loop h
  obtain ⟨z, hz⟩ := hp.surjective a.left
  let s : π ⁻¹' {a.left} := ⟨z, hz⟩
  obtain ⟨s', hs'⟩ := exists_fiber_axis hq frameAxes₂ a.left (frameAxes₁.axis s.val)
  have ht : frameTransport hp (a.loopPath b hab hba) s s =
      frameTransport hq (a.loopPath b hab hba) s' s' := by
    rw [← c.code_frame hp frameAxes₁ a b hab hba hi hc s,
      ← c.code_frame hq frameAxes₂ a b hab hba hi hc s', he]
  rw [hc]
  exact a.gauge_loop hp hq frameAxes₁ frameAxes₂ b hab hba hi s s' hs'.symm ht

end ClosedPart

end Wormholes.SmoothOne

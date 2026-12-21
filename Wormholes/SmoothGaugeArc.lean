module

public import Wormholes.SmoothGaugeArcBase

/-! # Matching two marked frame covers along an embedded arc -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology PinPoint.Stable

variable {E H M : Type*} [TopologicalSpace E] [TopologicalSpace H] [TopologicalSpace M]
  [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → M}

theorem frameLift_axes (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes₁ : FrameAxes E)
    (a : ChartArc M) (s : π ⁻¹' {a.left}) (x : Set.range a.path) :
    frameAxes₁.axis (a.frameLift hp s x) = frameAxes₁.axis s.val := by
  let : PreconnectedSpace (Icc a.lo a.hi) :=
    (isPreconnected_iff_preconnectedSpace).mp (convex_Icc a.lo a.hi).isPreconnected
  rcases x with ⟨_,x,rfl⟩
  rw [frameLift_path]
  have he := (frameAxes₁.cont.comp (a.frameParameterLift hp s).continuous).isConst_of_preconnectedSpace
    x ⟨a.lo,le_rfl,a.lt.le⟩
  simpa only [Function.comp_apply,(a.frameParameterLift_spec hp s).1] using he

/-- Matching the initial frame and the full transport matches both ends of an arc. -/
theorem gauge [T2Space M] (hp : IsQuotientCoveringMap π FrameLifts)
    (hq : IsQuotientCoveringMap ρ FrameLifts) {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H}
    (a : ChartArc M) (s : π ⁻¹' {a.left}) (s' : ρ ⁻¹' {a.left})
    (t : π ⁻¹' {a.right}) (t' : ρ ⁻¹' {a.right})
    (ha : frameAxes₁.axis s.val = frameAxes₂.axis s'.val)
    (he : frameTransport hp a.traverse s t = frameTransport hq a.traverse s' t') :
    ∃ g : GaugeOn π ρ frameAxes₁ frameAxes₂ (Set.range a.path),
      (∀ hs, g.map ⟨s.val,hs⟩ = s'.val) ∧ (∀ ht, g.map ⟨t.val,ht⟩ = t'.val) := by
  let : CompactSpace (Set.range a.path) :=
    isCompact_iff_compactSpace.mp (isCompact_range a.path.continuous)
  obtain ⟨g,hg⟩ := GaugeOn.of_sections hp hq (a.frameLift hp s) (a.frameLift hq s')
    (a.frameLift_over hp s) (a.frameLift_over hq s') (fun x => by
      rw [a.frameLift_axes hq frameAxes₂ s' x,a.frameLift_axes hp frameAxes₁ s x,ha])
  refine ⟨g,?_,?_⟩
  · intro hs
    have hh := hg 1 ⟨a.left,⟨_,rfl⟩⟩ (by
      simpa only [one_smul,frameLift_left] using (show π s.val ∈ range a.path from hs))
    simpa only [one_smul,frameLift_left] using hh
  · intro ht
    let r := frameTransport hp a.traverse s t
    have hr : r • a.frameLift hp s ⟨a.right,⟨_,rfl⟩⟩ = t.val := by
      rw [a.frameLift_right hp s t]
      exact smul_inv_smul r t.val
    have hr' : r • a.frameLift hq s' ⟨a.right,⟨_,rfl⟩⟩ = t'.val := by
      rw [a.frameLift_right hq s' t',← he]
      exact smul_inv_smul r t'.val
    have hh := hg r ⟨a.right,⟨_,rfl⟩⟩ (by rw [hr]; exact ht)
    simpa only [hr,hr'] using hh

end Wormholes.SmoothOne.ChartArc

module

public import Wormholes.SmoothGaugeOn
public import Wormholes.SmoothLoopTransportGlue

/-! # Gluing two compatible equivariant frame maps over closed subspaces -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.GaugeOn

open PinPoint.Stable

variable {E H M : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → M}
    {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H} {S T : Set M}
    (hp : IsQuotientCoveringMap π FrameLifts) (hS : IsClosed S) (hT : IsClosed T)
    (g : GaugeOn π ρ frameAxes₁ frameAxes₂ S) (g' : GaugeOn π ρ frameAxes₁ frameAxes₂ T)
    (h : ∀ (x : E) (hx : π x ∈ S) (hx' : π x ∈ T), g.map ⟨x, hx⟩ = g'.map ⟨x, hx'⟩)

include hp hS hT h in
theorem exists_union :
    ∃ k : GaugeOn π ρ frameAxes₁ frameAxes₂ (S ∪ T),
      (∀ (x : E) (hx : π x ∈ S), k.map ⟨x, Or.inl hx⟩ = g.map ⟨x, hx⟩) ∧
      (∀ (x : E) (hx : π x ∈ T), k.map ⟨x, Or.inr hx⟩ = g'.map ⟨x, hx⟩) := by
  obtain ⟨f, hl, hr⟩ := exists_closed_union_lift (hS.preimage hp.continuous)
    (hT.preimage hp.continuous) g.map g'.map h
  refine ⟨⟨f, ?_, ?_, ?_⟩, hl, hr⟩
  · rintro ⟨x, hx | hx⟩
    · exact (congrArg ρ (hl x hx)).trans (g.base ⟨x, hx⟩)
    · exact (congrArg ρ (hr x hx)).trans (g'.base ⟨x, hx⟩)
  · rintro ⟨x, hx | hx⟩
    · exact (congrArg frameAxes₂.axis (hl x hx)).trans (g.axes ⟨x, hx⟩)
    · exact (congrArg frameAxes₂.axis (hr x hx)).trans (g'.axes ⟨x, hx⟩)
  · rintro q ⟨x, hx | hx⟩ _
    · have hxq : π (q • x) ∈ S := by rwa [hp.map_smul]
      exact (hl _ hxq).trans ((g.equiv q ⟨x, hx⟩ hxq).trans (congrArg (q • ·) (hl x hx).symm))
    · have hxq : π (q • x) ∈ T := by rwa [hp.map_smul]
      exact (hr _ hxq).trans ((g'.equiv q ⟨x, hx⟩ hxq).trans (congrArg (q • ·) (hr x hx).symm))

def union : GaugeOn π ρ frameAxes₁ frameAxes₂ (S ∪ T) := (exists_union hp hS hT g g' h).choose

theorem union_left (x : E) (hx : π x ∈ S) :
    (union hp hS hT g g' h).map ⟨x, Or.inl hx⟩ = g.map ⟨x, hx⟩ :=
  (exists_union hp hS hT g g' h).choose_spec.1 x hx

theorem union_right (x : E) (hx : π x ∈ T) :
    (union hp hS hT g g' h).map ⟨x, Or.inr hx⟩ = g'.map ⟨x, hx⟩ :=
  (exists_union hp hS hT g g' h).choose_spec.2 x hx

end Wormholes.SmoothOne.GaugeOn

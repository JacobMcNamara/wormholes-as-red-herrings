module

public import Wormholes.SmoothFrameTransport

/-! # Equivariant maps preserving the two chosen axes over a subset of the base -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open PinPoint.Stable

structure GaugeOn {E H M : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] (π : E → M) (ρ : H → M)
    (frameAxes₁ : FrameAxes E) (frameAxes₂ : FrameAxes H) (S : Set M) where
  map : C(π ⁻¹' S, H)
  base : ∀ z, ρ (map z) = π z.val
  axes : ∀ z, frameAxes₂.axis (map z) = frameAxes₁.axis z.val
  equiv : ∀ (q : FrameLifts) (z : π ⁻¹' S) (hz : π (q • z.val) ∈ S),
    map ⟨q • z.val, hz⟩ = q • map z

namespace GaugeOn

variable {E H M : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → M}
    {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H}

/-- Agreement at a single point in a fiber implies agreement throughout that fiber. -/
theorem ext_fiber (hp : IsQuotientCoveringMap π FrameLifts) {S T : Set M}
    (g : GaugeOn π ρ frameAxes₁ frameAxes₂ S) (g' : GaugeOn π ρ frameAxes₁ frameAxes₂ T) {x y : E}
    (hx : π x ∈ S) (hx' : π x ∈ T) (hy : π y ∈ S) (hy' : π y ∈ T)
    (he : π x = π y) (h : g.map ⟨x, hx⟩ = g'.map ⟨x, hx'⟩) :
    g.map ⟨y, hy⟩ = g'.map ⟨y, hy'⟩ := by
  obtain ⟨q, hq⟩ := hp.apply_eq_iff_mem_orbit.mp he.symm
  change q • x = y at hq
  subst y
  exact (g.equiv q ⟨x, hx⟩ hy).trans
    ((congrArg (q • ·) h).trans (g'.equiv q ⟨x, hx'⟩ hy').symm)

end GaugeOn
end Wormholes.SmoothOne

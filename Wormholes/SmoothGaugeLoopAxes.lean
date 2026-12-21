module

public import Wormholes.SmoothGaugeOn

/-! # Prescribed axes and transported lifts in quaternion-cover fibers -/

public section

namespace Wormholes.SmoothOne

open PinPoint.Stable

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MulAction FrameLifts H] {ρ : H → M}

/-- Every pair of marked axes is realized in every fiber. -/
theorem exists_fiber_axis (hq : IsQuotientCoveringMap ρ FrameLifts) (frameAxes₁ : FrameAxes H)
    (x : M) (a : Bool × Bool) : ∃ s : ρ ⁻¹' {x}, frameAxes₁.axis s.val = a := by
  obtain ⟨z, hz⟩ := hq.surjective x
  obtain ⟨q, hq'⟩ := project_surjective
    (a.1 ^^ (frameAxes₁.axis z).1, a.2 ^^ (frameAxes₁.axis z).2)
  refine ⟨frameRelabel hq q ⟨z, hz⟩, ?_⟩
  rw [frameRelabel_val, frameAxes₁.equiv, hq']
  simp

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}

/-- Transport is the identity relative to the transported endpoint lift. -/
theorem frameTransport_monodromy (hp : IsQuotientCoveringMap π FrameLifts) {x y : M}
    (γ : Path x y) (s : π ⁻¹' {x}) :
    frameTransport hp γ s (hp.isCoveringMap.monodromy (.mk γ) s) = 1 := by
  apply (frameTransport_eq_iff hp γ s _ 1).mpr
  simp only [inv_one, frameRelabel_one]

/-- The two discrete axes are unchanged along a lifted path. -/
theorem frameAxes_monodromy (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes₂ : FrameAxes E)
    {x y : M} (γ : Path x y) (s : π ⁻¹' {x}) :
    frameAxes₂.axis (hp.isCoveringMap.monodromy (.mk γ) s).val = frameAxes₂.axis s.val := by
  rw [hp.isCoveringMap.coe_monodromy_mk]
  have hc := (frameAxes₂.cont.comp (hp.isCoveringMap.liftPath γ s.val
    (γ.source.trans s.property.symm)).continuous).isConst_of_preconnectedSpace 1 0
  simpa only [Function.comp_apply, hp.isCoveringMap.liftPath_zero] using hc

end Wormholes.SmoothOne

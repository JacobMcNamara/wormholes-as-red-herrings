module

public import Wormholes.SmoothGlueLoopBase
public import Wormholes.SmoothGlueLoopDescend

/-! # Sections on the circle obtained by gluing an interval's endpoints -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {E N : Type*} [TopologicalSpace E] [TopologicalSpace N] [T2Space N]
  [MulAction FrameLifts E] {ρ : E → N} (hq : IsQuotientCoveringMap ρ FrameLifts)

/-- For a loop whose parametrization identifies only its endpoint parameters,
trivial transport is equivalent to a section on the image. The lift descends
through the compact-to-Hausdorff quotient onto that image. -/
theorem frameTransport_quotient_loop_iff {x : N} (γ : Path x x)
    (hfiber : ∀ u v : unitInterval, γ u = γ v →
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
    (s : ρ ⁻¹' {x}) :
    frameTransport hq γ s s = 1 ↔ HasSection ρ (Set.range γ) := by
  constructor
  · intro ht
    let Γ := hq.isCoveringMap.liftPath γ s.val (γ.source.trans s.property.symm)
    have h₀ : Γ 0 = s.val := hq.isCoveringMap.liftPath_zero _ _ _
    have h₁ : Γ 1 = s.val := by
      simpa only [ht, inv_one, one_smul] using frameTransport_lift_endpoint hq γ s s
    have hf : ∀ u v, γ u = γ v → Γ u = Γ v := by
      intro u v huv
      rcases hfiber u v huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact h₀.trans h₁.symm
      · exact h₁.trans h₀.symm
    obtain ⟨F, hF⟩ := exists_descended_continuousMap γ.toContinuousMap Γ hf
    refine ⟨F, ?_⟩
    rintro ⟨_, t, rfl⟩
    exact (congrArg ρ (hF t)).trans
      (congrFun (hq.isCoveringMap.liftPath_lifts γ s.val
        (γ.source.trans s.property.symm)) t)
  · exact frameTransport_loop_eq_one_of_section hq γ Set.Subset.rfl ⟨0, γ.source⟩ s

namespace Glue

variable {M : Type*} [TopologicalSpace M] {B : Set M} {C : Set N}
  {a b : B} (gluing : Glue B C a b)

/-- The interval component closed by the specified gluing admits a section
exactly when its quaternion frame holonomy is trivial. -/
theorem loop_section_iff (h : Classified B) (hm : h.mate b = a)
    (s : ρ ⁻¹' {gluing.quotientMap b.val}) :
    frameTransport hq (gluing.loop h hm) s s = 1 ↔
      HasSection ρ (gluing.quotientMap '' connectedComponent b.val) := by
  rw [← gluing.loop_range h hm]
  exact frameTransport_quotient_loop_iff hq (gluing.loop h hm)
    (fun u v => (gluing.loop_fiber h hm u v).mp) s

end Glue

end Wormholes.SmoothOne

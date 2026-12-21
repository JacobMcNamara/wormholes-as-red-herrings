module

public import Wormholes.GermLocalTotal
public import Wormholes.GermLocalBundle

/-!
# Presenting a discrete principal bundle by its local system

The fiber equivalences send the sheets in the total space to translates
of the original local sections. This gives a continuous bijection over
the base. Since both projections are local homeomorphisms, the comparison
itself is a local homeomorphism and hence has a continuous inverse.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

universe u v w

variable {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]

namespace LocalSystem

variable (P : LocalSystem G X)

theorem continuous_right (g : G) :
    Continuous (fun p : P.Total => (⟨p.base, p.coord * g⟩ : P.Total)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, c⟩
  change Tendsto _ (𝓝 (⟨x, c⟩ : P.Total)) (𝓝 (⟨x, c * g⟩ : P.Total))
  rw [P.nhds_total, P.nhds_total, tendsto_map'_iff]
  refine tendsto_map.congr' ?_
  exact Eventually.of_forall fun y => Total.ext rfl (mul_assoc (P.chart x y) c g).symm

/-- The total space with its canonical principal right action. -/
def bundle : LocalBundle G X P.Total where
  proj := Total.base
  localHomeomorph := P.isCoveringMap_base.isLocalHomeomorph
  surjective x := ⟨⟨x, 1⟩, rfl⟩
  act p g := ⟨p.base, p.coord * g⟩
  act_one p := Total.ext rfl (mul_one p.coord)
  act_mul p g h := Total.ext rfl (mul_assoc p.coord g h)
  proj_act _ _ := rfl
  act_continuous := P.continuous_right
  fiber_bijective p := by
    constructor
    · intro g h he
      exact mul_left_cancel (show p.coord * g = p.coord * h from
        congrArg (fun q => q.val.coord) he)
    · rintro ⟨⟨x, d⟩, hx⟩
      exact ⟨p.coord⁻¹ * d, Subtype.ext (Total.ext hx.symm (mul_inv_cancel_left p.coord d))⟩

end LocalSystem

namespace LocalBundle

variable {E : Type v} [TopologicalSpace E] (B : LocalBundle G X E)

/-- Evaluate a fiber coordinate in the original bundle. -/
def evaluate (p : B.system.Total) : E := (B.fiberEquiv p.base p.coord).val

theorem proj_evaluate (p : B.system.Total) : B.proj (B.evaluate p) = p.base :=
  (B.fiberEquiv p.base p.coord).property

theorem evaluate_sheet (x : X) (g : G) (y : X) :
    B.evaluate (B.system.sheet x g y) = B.act (B.frame x y) g :=
  (B.act_mul _ _ _).symm

theorem continuous_evaluate : Continuous B.evaluate := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, c⟩
  change Tendsto B.evaluate (𝓝 (⟨x, c⟩ : B.system.Total)) (𝓝 (B.act (B.point x) c))
  rw [B.system.nhds_total, tendsto_map'_iff]
  have h := ((B.act_continuous c).continuousAt.comp (B.continuousAt_frame x)).tendsto
  rw [Function.comp_apply, B.frame_self] at h
  exact h.congr' (Eventually.of_forall fun y => (B.evaluate_sheet x c y).symm)

theorem bijective_evaluate : Function.Bijective B.evaluate := by
  constructor
  · rintro ⟨x, c⟩ ⟨y, d⟩ h
    have e : x = y :=
      (B.proj_evaluate ⟨x, c⟩).symm.trans ((congrArg B.proj h).trans (B.proj_evaluate ⟨y, d⟩))
    subst y
    exact LocalSystem.Total.ext rfl (B.act_injective (B.point x) h)
  · intro e
    obtain ⟨g, hg⟩ := (B.fiberEquiv (B.proj e)).surjective ⟨e, rfl⟩
    exact ⟨⟨B.proj e, g⟩, congrArg Subtype.val hg⟩

/-- The chosen coordinates give a homeomorphism of principal bundles. -/
def presentation : B.system.Total ≃ₜ E := by
  have h : IsLocalHomeomorph (B.proj ∘ B.evaluate) := by
    rw [show B.proj ∘ B.evaluate = LocalSystem.Total.base from funext B.proj_evaluate]
    exact B.system.isCoveringMap_base.isLocalHomeomorph
  exact (h.of_comp B.localHomeomorph B.continuous_evaluate).toHomeomorphOfBijective
    B.bijective_evaluate

theorem presentation_apply (x : X) (g : G) :
    B.presentation ⟨x, g⟩ = B.act (B.point x) g := rfl

theorem proj_presentation (p : B.system.Total) : B.proj (B.presentation p) = p.base :=
  B.proj_evaluate p

theorem presentation_act (p : B.system.Total) (g : G) :
    B.presentation ⟨p.base, p.coord * g⟩ = B.act (B.presentation p) g :=
  (B.act_mul _ _ _).symm

theorem presentation_symm_base (e : E) : (B.presentation.symm e).base = B.proj e := by
  rw [← B.proj_presentation, B.presentation.apply_symm_apply]

theorem presentation_symm_act (e : E) (g : G) :
    B.presentation.symm (B.act e g) =
      ⟨(B.presentation.symm e).base, (B.presentation.symm e).coord * g⟩ := by
  apply B.presentation.injective
  rw [B.presentation.apply_symm_apply, B.presentation_act, B.presentation.apply_symm_apply]

end LocalBundle

end Wormholes.Spatial.Germ

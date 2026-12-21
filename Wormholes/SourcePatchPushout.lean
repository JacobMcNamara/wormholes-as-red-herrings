module

public import Wormholes.SourceOpenUnion
public import Wormholes.SourceGermChart

/-!
# Gluing restrictions of a single 𝓧-structure

The square formed by restricting an 𝓧-structure to two open sets, their
intersection and their union is a pushout for an ordinary stack.
For a space-valued sheaf it has the extension property, strengthened
to the pushout property for disjoint opens.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources₁ : SmoothStack.{u,v,h,v',u'} smoothModel}

theorem part_pushout (M : sources₁.XManifold) (U V : Opens M.base.space) :
    IsPushout (withinOpen M (inf_le_left : U ⊓ V ≤ U))
      (withinOpen M (inf_le_right : U ⊓ V ≤ V))
      (withinOpen M (le_sup_left : U ≤ U ⊔ V))
      (withinOpen M (le_sup_right : V ≤ U ⊔ V)) := by
  have hl : Mono (withinOpen M (le_sup_left : U ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_left : U ≤ U ⊔ V)
  have hr : Mono (withinOpen M (le_sup_right : V ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_right : V ≤ U ⊔ V)
  apply Binary.existing_pushout (F := sources₁.value) (J := Spacetime.site smoothModel)
  · rw [withinOpen_comp, withinOpen_comp]
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pullback U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pushout U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_cover U V

variable {descentLevel : DescentLevel} {sources₂ : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

theorem part_weak (M : sources₂.XManifold) (U V : Opens M.base.space) :
    WeakPushout (withinOpen M (inf_le_left : U ⊓ V ≤ U))
      (withinOpen M (inf_le_right : U ⊓ V ≤ V))
      (withinOpen M (le_sup_left : U ≤ U ⊔ V))
      (withinOpen M (le_sup_right : V ≤ U ⊔ V)) := by
  have hl : Mono (withinOpen M (le_sup_left : U ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_left : U ≤ U ⊔ V)
  have hr : Mono (withinOpen M (le_sup_right : V ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_right : V ≤ U ⊔ V)
  apply FullDescent.existing_weak (F := sources₂.value) (J := Spacetime.site smoothModel)
  · rw [withinOpen_comp, withinOpen_comp]
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pullback U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pushout U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_cover U V

theorem part_disjoint (M : sources₂.XManifold) (U V : Opens M.base.space)
    (hd : (U ⊓ V : Opens M.base.space) ≤ ⊥) :
    IsPushout (withinOpen M (inf_le_left : U ⊓ V ≤ U))
      (withinOpen M (inf_le_right : U ⊓ V ≤ V))
      (withinOpen M (le_sup_left : U ≤ U ⊔ V))
      (withinOpen M (le_sup_right : V ≤ U ⊔ V)) := by
  have hl : Mono (withinOpen M (le_sup_left : U ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_left : U ≤ U ⊔ V)
  have hr : Mono (withinOpen M (le_sup_right : V ≤ U ⊔ V)).base := by
    rw [withinOpen_base]
    exact M.base.openInclusion_mono (le_sup_right : V ≤ U ⊔ V)
  apply FullDescent.existing_disjoint (F := sources₂.value) (J := Spacetime.site smoothModel)
  · rw [withinOpen_comp, withinOpen_comp]
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pullback U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_pushout U V
  · simp only [withinOpen_base]
    exact M.base.openInclusion_cover U V
  · apply (Spacetime.mem_site_iff _).mpr
    exact fun x => (show False from hd x.property).elim

end Wormholes.Source.SmoothStack.GermRep

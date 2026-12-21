module

public import Wormholes.SourceTimeTranslationsAdjoinComponent
public import Wormholes.SourceTimeTranslationsReindex

/-!
# Existence of the finite coproduct, with the stated inclusions
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

open Set
universe b w

namespace Components
variable {ι : Type w} (D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources) [Finite ι]

theorem exists_sum : ∃ T, Nonempty (Components D T) := by
  refine Finite.induction_empty_option
    (P := fun α => ∀ f : α → CompactTimeTranslations.{u,v,h,v',u',b} sources, ∃ T, Nonempty (Components f T))
    ?_ ?_ ?_ ι D
  · intro α β e h f
    obtain ⟨T,⟨q⟩⟩ := h (f ∘ e)
    exact ⟨T,⟨reindex f e q⟩⟩
  · exact fun f => ⟨empty sources,⟨ofEmpty f⟩⟩
  · intro α _ h f
    obtain ⟨T,⟨q⟩⟩ := h (fun i => f (some i))
    exact ⟨optionSum f T,⟨ofOption f q⟩⟩

def total : CompactTimeTranslations.{u,v,h,v',u',b} sources := (exists_sum D).choose

def assemble : Components D (total D) := (exists_sum D).choose_spec.some

end Components
end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct


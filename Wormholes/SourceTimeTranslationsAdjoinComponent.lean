module

public import Wormholes.SourceTimeTranslationsComponents
public import Wormholes.SourceTimeTranslationsSum
public import Wormholes.SourceTimeTranslationsSumSides

/-!
# Adjoining a component to a product with time translations

Use `Option ι` to index the components. The new component, indexed
by `none`, is the left summand. Those indexed by `some i` form
the right summand. Verify the coproduct properties for the ambient
𝓧-manifolds and for the germs along t = 0, and check the future
and past sides of the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

open CategoryTheory Set Wormholes.Spatial.Germ

universe u v h v' u' b w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {ι : Type w}
  (D : Option ι → CompactTimeTranslations.{u,v,h,v',u',b} sources)

def optionSum (compactTranslations : CompactTimeTranslations.{u,v,h,v',u',b} sources) :
    CompactTimeTranslations.{u,v,h,v',u',b} sources where
  SpatialFactor := (D none).SpatialFactor ⊕ compactTranslations.SpatialFactor
  translations := (D none).translations.sum compactTranslations.translations

variable {compactTranslations : CompactTimeTranslations.{u,v,h,v',u',b} sources} (q : Components (fun i =>
  D (some i)) compactTranslations)

def ofOption : Components D (optionSum D compactTranslations) := by
  let j : (D none).translations.Pair compactTranslations.translations (optionSum D compactTranslations).translations :=
    (D none).translations.sumPair compactTranslations.translations
  let l : ∀ k, (D k).translations.Inclusion (optionSum D compactTranslations).translations
    | none => j.leftInclusion
    | some i => (q.leg i).comp j.rightInclusion
  refine ⟨l,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rcases j.cover z with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact ⟨none,x,hx⟩
    obtain ⟨i,x,hx⟩ := q.cover y
    exact ⟨some i,x,(congrArg j.rightInclusion.app.base.toFun hx).trans hy⟩
  · rintro (_|i) (_|k) x y h
    · rfl
    · exact (disjoint_left.mp j.disjoint ⟨x,h⟩ ⟨(q.leg k).app.base y,rfl⟩).elim
    · exact (disjoint_left.mp j.disjoint ⟨y,rfl⟩ ⟨(q.leg i).app.base x,h⟩).elim
    · exact congrArg some (q.separate x y (j.rightInclusion.injective h))
  · intro Y f
    obtain ⟨m,hm,mu⟩ := q.universal fun i => f (some i)
    obtain ⟨n,⟨hn,hn'⟩,nu⟩ := (D none).translations.sumPair_universal compactTranslations.translations (f none) m
    refine ⟨n,?_,?_⟩
    · rintro (_|i)
      · exact hn
      · change ((q.leg i).app ≫ ((D none).translations.sumPair compactTranslations.translations).rightInclusion.app) ≫
          n = _
        rw [Category.assoc,hn',hm]
    · intro g hg
      apply nu
      refine ⟨hg none,mu _ ?_⟩
      intro i
      erw [← Category.assoc]
      exact hg (some i)
  · intro Y f
    obtain ⟨m,hm,mu⟩ := q.zeroSlice_universal fun i => f (some i)
    obtain ⟨n,⟨hn,hn'⟩,nu⟩ := j.zeroSliceCone.universal (f none) m
    refine ⟨n,?_,?_⟩
    · rintro (_|i)
      · exact hn
      · change ((q.leg i).comp j.rightInclusion).zeroSlice ≫ n = _
        change j.rightInclusion.zeroSlice ≫ n = m at hn'
        erw [Inclusion.comp_zeroSlice,Category.assoc,hn',hm]
    · intro g hg
      apply nu
      refine ⟨hg none,mu _ ?_⟩
      intro i
      change (q.leg i).zeroSlice ≫ j.rightInclusion.zeroSlice ≫ g = _
      rw [← Category.assoc,← Inclusion.comp_zeroSlice]
      exact hg (some i)
  · intro Y f
    have hu := j.omits_future f
    rw [q.future] at hu
    refine hu.trans ⟨?_,?_⟩
    · rintro ⟨h,k⟩ (_|i)
      · exact h
      · change OmitsSide (((q.leg i).comp j.rightInclusion).zeroSlice ≫ f) _
        rw [Inclusion.comp_zeroSlice,Category.assoc]
        exact k i
    · intro h
      refine ⟨h none,fun i => ?_⟩
      rw [← Category.assoc,← Inclusion.comp_zeroSlice]
      exact h (some i)
  · intro Y f
    have hu := j.omits_past f
    rw [q.past] at hu
    refine hu.trans ⟨?_,?_⟩
    · rintro ⟨h,k⟩ (_|i)
      · exact h
      · change OmitsSide (((q.leg i).comp j.rightInclusion).zeroSlice ≫ f) _
        rw [Inclusion.comp_zeroSlice,Category.assoc]
        exact k i
    · intro h
      refine ⟨h none,fun i => ?_⟩
      rw [← Category.assoc,← Inclusion.comp_zeroSlice]
      exact h (some i)

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

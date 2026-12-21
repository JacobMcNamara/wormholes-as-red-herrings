module

public import Wormholes.SourceTimeTranslationsConjugate
public import Wormholes.SourceTimeTranslationsReflect
public import Wormholes.SourceTimeTranslationsPair

/-!
# Restricting conjugation and reflection squares to germs of spacetime along the slice

An inclusion that intertwines the ambient identifications intertwines
the induced identifications on germs of spacetime along the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory

universe u v h v' u' b c d e
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation}
  {SpatialFactor : Type b} {Q : Type c} {S : Type d} {T : Type e}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q] [TopologicalSpace S] [TopologicalSpace T]
  {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₂ :
    TimeTranslationsOnProduct sources Q} {translations₃ : TimeTranslationsOnProduct sources S}
    {translations₄ : TimeTranslationsOnProduct sources T}

@[reassoc] theorem Conjugate.inclusion_zeroSlice (r : translations₁.Conjugate translations₂ conjugation) (R : translations₃.Conjugate translations₄ conjugation)
    (i : translations₁.Inclusion translations₃) (j : translations₂.Inclusion translations₄)
    (h : i.app ≫ R.conjugateIso.hom = r.conjugateIso.hom ≫ conjugation.bar.map j.app) :
    i.zeroSlice ≫ R.zeroSlice.hom = r.zeroSlice.hom ≫ conjugation.germBar.map j.zeroSlice := by
  have e : i.zeroSliceArrow ≫ R.zeroSliceIso.hom = r.zeroSliceIso.hom ≫
    conjugation.barGermRep.map j.zeroSliceArrow :=
    hom_ext h
  unfold Inclusion.zeroSlice
  erw [conjugation.germBar_map]
  exact ((germs sources).map_comp _ _).symm.trans
    (((germs sources).congr_map e).trans ((germs sources).map_comp _ _))

@[reassoc] theorem Reflect.inclusion_zeroSlice (r : translations₁.Reflect conjugation) (R : translations₃.Reflect conjugation)
    (i : translations₁.Inclusion translations₃) (h : i.app ≫ R.reflection.hom = r.reflection.hom ≫
      conjugation.bar.map i.app) :
    i.zeroSlice ≫ R.zeroSlice.hom = r.zeroSlice.hom ≫ conjugation.germBar.map i.zeroSlice := by
  have e : i.zeroSliceArrow ≫ R.zeroSliceIso.hom = r.zeroSliceIso.hom ≫
    conjugation.barGermRep.map i.zeroSliceArrow :=
    hom_ext h
  unfold Inclusion.zeroSlice
  erw [conjugation.germBar_map]
  exact ((germs sources).map_comp _ _).symm.trans
    (((germs sources).congr_map e).trans ((germs sources).map_comp _ _))

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

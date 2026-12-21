module

public import Wormholes.SourceLocalCylinderModel
public import Wormholes.SourceLocalIntertwine
public import Wormholes.SourceTimeTranslationsPair

/-!
# Extending a time-preserving inclusion to the product and restricting to time zero
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

open CategoryTheory Wormholes.Spatial Germ

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B R : Boundary.{w} Component}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {P' : Type b'} [TopologicalSpace P']

local notation "germOf" => Functor.obj (germs sources)

structure Inclusion (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    LocalCylinderModel sliceFunctor R P') where
  modelMap : cylinderModel₁.modelSpacetime ⟶ cylinderModel₂.modelSpacetime
  injective : Function.Injective modelMap.toFun
  time : ∀ x, (cylinderModel₂.timeCoordinate.coordinates (modelMap x)).1 =
    (cylinderModel₁.timeCoordinate.coordinates x).1
  comm : ∀ t, cylinderModel₁.timeCoordinate.timeTranslation t ≫ modelMap = modelMap ≫
    cylinderModel₂.timeCoordinate.timeTranslation t
  ambientMap : cylinderModel₁.ambient ⟶ cylinderModel₂.ambient
  base : ambientMap.base ≫ cylinderModel₂.modelInclusion = cylinderModel₁.modelInclusion ≫ modelMap
  intertwinesTranslations : ∀ {Y : sources.XManifold} {t : ℝ} {f g : Y ⟶ cylinderModel₁.ambient},
    cylinderModel₁.translationRelation.Translates t f g → cylinderModel₂.translationRelation.Translates t (f ≫
      ambientMap) (g ≫ ambientMap)

namespace Inclusion

variable {cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor} {cylinderModel₂ :
  LocalCylinderModel sliceFunctor R P'} (j : cylinderModel₁.Inclusion cylinderModel₂)

def leg : cylinderModel₁.ambient ⟶ cylinderModel₂.extend.translations.ambient := j.ambientMap ≫
    cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0

theorem leg_base : j.leg.base = cylinderModel₁.modelInclusion ≫ j.modelMap := by
  change j.ambientMap.base ≫ (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0).base = _
  rw [cylinderModel₂.translationRelation.leg_zero_base, j.base]

theorem timeTranslation_base (t : ℝ) :
    cylinderModel₁.timeCoordinate.timeTranslation t ≫ j.modelMap = j.modelMap ≫
      (cylinderModel₂.extend.translations.timeTranslation ((AddMonoidHom.id ℝ) t)).base := by
  change cylinderModel₁.timeCoordinate.timeTranslation t ≫ j.modelMap = j.modelMap ≫
    (cylinderModel₂.translationRelation.timeTranslation cylinderModel₂.cover t).base
  rw [cylinderModel₂.translationRelation.timeTranslation_base, j.comm]

theorem intertwines : cylinderModel₁.translationRelation.Intertwines cylinderModel₂.extend.translations
    (AddMonoidHom.id ℝ) j.leg := by
  intro Y t f g h
  have e := cylinderModel₂.translationRelation.leg_zero_translates cylinderModel₂.cover t (f ≫ j.ambientMap)
    (g ≫ j.ambientMap) (j.intertwinesTranslations h)
  rw [Category.assoc, Category.assoc] at e
  change f ≫ (j.ambientMap ≫ cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0) ≫
    cylinderModel₂.translationRelation.timeTranslation cylinderModel₂.cover t = g ≫ j.ambientMap ≫
    cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0
  rw [Category.assoc]
  exact e

def extend : cylinderModel₁.extend.translations.Inclusion cylinderModel₂.extend.translations where
  app := cylinderModel₁.translationRelation.map cylinderModel₁.cover cylinderModel₂.extend.translations
    (AddMonoidHom.id ℝ) j.modelMap j.leg
    j.timeTranslation_base j.leg_base j.intertwines
  injective := by
    erw [cylinderModel₁.translationRelation.map_base]
    exact j.injective
  comm t := cylinderModel₁.translationRelation.map_timeTranslation cylinderModel₁.cover
    cylinderModel₂.extend.translations (AddMonoidHom.id ℝ) j.modelMap j.leg
    j.timeTranslation_base j.leg_base j.intertwines t
  time x := by
    erw [cylinderModel₁.translationRelation.map_base]
    exact j.time x

theorem extend_base : j.extend.app.base = j.modelMap :=
  cylinderModel₁.translationRelation.map_base cylinderModel₁.cover cylinderModel₂.extend.translations
    (AddMonoidHom.id ℝ) j.modelMap j.leg j.timeTranslation_base j.leg_base j.intertwines

theorem extend_leg : cylinderModel₁.translationRelation.leg cylinderModel₁.cover 0 ≫ j.extend.app =
    j.ambientMap ≫ cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0 :=
  cylinderModel₁.translationRelation.zero_map cylinderModel₁.cover cylinderModel₂.extend.translations
    (AddMonoidHom.id ℝ) j.modelMap j.leg j.timeTranslation_base j.leg_base j.intertwines

theorem zeroSlice_iff (x : cylinderModel₁.ambient.base.space) :
    j.ambientMap.base x ∈ cylinderModel₂.zeroSlice.carrier ↔ x ∈ cylinderModel₁.zeroSlice.carrier := by
  change (cylinderModel₂.timeCoordinate.coordinates ((j.ambientMap.base ≫ cylinderModel₂.modelInclusion)
    x)).1 = 0 ↔ (cylinderModel₁.timeCoordinate.coordinates (cylinderModel₁.modelInclusion x)).1 = 0
  rw [j.base, Spacetime.comp_apply, j.time]

def zeroSliceArrow : cylinderModel₁.zeroSlice ⟶ cylinderModel₂.zeroSlice := ⟨j.ambientMap, fun x =>
    (j.zeroSlice_iff x).mpr⟩

def zeroSlice : germOf cylinderModel₁.zeroSlice ⟶ germOf cylinderModel₂.zeroSlice :=
    (germs sources).map j.zeroSliceArrow

theorem zeroSlice_extend : j.zeroSlice ≫ cylinderModel₂.zeroSliceIso.hom = cylinderModel₁.zeroSliceIso.hom ≫
    j.extend.zeroSlice := by
  unfold zeroSlice zeroSliceIso TimeTranslationsOnProduct.Inclusion.zeroSlice
  erw [TimeTranslationsOnProduct.patchSliceOfBase_hom, TimeTranslationsOnProduct.patchSliceOfBase_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext j.extend_leg.symm)

end Inclusion

end Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

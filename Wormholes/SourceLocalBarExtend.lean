module

public import Wormholes.SourceLocalComparison

/-!
# Extending a local map to the conjugate product with time translations
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

universe b b'
variable {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']

namespace LocalCylinderModel
variable (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
  LocalCylinderModel sliceFunctor D P')
  (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)

namespace BarMap
variable {cylinderModel₁ cylinderModel₂ conjugation σ} (j : cylinderModel₁.BarMap cylinderModel₂ conjugation σ)

def globalMap : cylinderModel₁.extend.translations.ambient ⟶
    conjugation.bar.obj cylinderModel₂.extend.translations.ambient :=
  cylinderModel₁.translationRelation.map cylinderModel₁.cover (target cylinderModel₂ conjugation) σ j.baseMap
    j.localMap
    j.baseMap_timeTranslation j.localMap_base j.intertwines

theorem globalMap_base : j.globalMap.base = j.baseMap :=
  cylinderModel₁.translationRelation.map_base cylinderModel₁.cover (target cylinderModel₂ conjugation) σ
    j.baseMap j.localMap
    j.baseMap_timeTranslation j.localMap_base j.intertwines

theorem globalMap_timeTranslation (s : ℝ) : cylinderModel₁.extend.translations.timeTranslation s ≫ j.globalMap =
    j.globalMap ≫ conjugation.bar.map (cylinderModel₂.extend.translations.timeTranslation (σ s)) :=
  cylinderModel₁.translationRelation.map_timeTranslation cylinderModel₁.cover (target cylinderModel₂
    conjugation) σ j.baseMap j.localMap
    j.baseMap_timeTranslation j.localMap_base j.intertwines s

theorem leg_globalMap :
    cylinderModel₁.translationRelation.leg cylinderModel₁.cover 0 ≫ j.globalMap = j.app ≫
      conjugation.bar.map (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0) :=
  cylinderModel₁.translationRelation.zero_map cylinderModel₁.cover (target cylinderModel₂ conjugation) σ
    j.baseMap j.localMap
    j.baseMap_timeTranslation j.localMap_base j.intertwines

instance globalMap_isIso : IsIso j.globalMap := by
  apply (isIso_iff_base _).mpr
  rw [j.globalMap_base,baseMap]
  have h : cylinderModel₂.modelSpacetime = (conjugation.bar.obj
    cylinderModel₂.extend.translations.ambient).base :=
    (conjugation.base cylinderModel₂.extend.translations.ambient).symm
  exact (j.modelIso ≪≫ eqToIso h).isIso_hom

def iso : cylinderModel₁.extend.translations.ambient ≅ conjugation.bar.obj
    cylinderModel₂.extend.translations.ambient := asIso j.globalMap

theorem coord (x : cylinderModel₁.extend.translations.ambient.base.space) :
    cylinderModel₂.extend.translations.coordinates ((eqToHom (conjugation.base
      cylinderModel₂.extend.translations.ambient)).toFun (j.iso.hom.base x)) =
      cylinderModel₂.timeCoordinate.coordinates (j.modelIso.hom x) := by
  change (target cylinderModel₂ conjugation).coordinates (j.globalMap.base x) = _
  erw [j.globalMap_base]
  exact j.baseMap_coord x

def localSlice : cylinderModel₁.zeroSlice ⟶ conjugation.barGermRep.obj cylinderModel₂.zeroSlice where
  arrow := j.app
  valid := by
    intro x hx
    change (cylinderModel₂.timeCoordinate.coordinates ((j.app.base ≫
      eqToHom (conjugation.base cylinderModel₂.ambient) ≫ cylinderModel₂.modelInclusion).toFun x)).1 = 0
    rw [j.base,Spacetime.comp_apply,j.time,show (cylinderModel₁.timeCoordinate.coordinates
      (cylinderModel₁.modelInclusion x)).1 = 0 from hx,map_zero]

def zeroSlice : germOf cylinderModel₁.zeroSlice ⟶ conjugation.germBar.obj (germOf cylinderModel₂.zeroSlice) :=
    (germFunctor).map j.localSlice

theorem zeroSlice_extend (m : cylinderModel₁.extend.translations.zeroSlice ⟶
    conjugation.barGermRep.obj cylinderModel₂.extend.translations.zeroSlice)
    (hm : m.arrow = j.globalMap) :
    j.zeroSlice ≫ conjugation.germBar.map cylinderModel₂.zeroSliceIso.hom = cylinderModel₁.zeroSliceIso.hom ≫
      (germFunctor).map m := by
  let w := cylinderModel₁.extend.translations.patchSliceMapOfBase (cylinderModel₁.translationRelation.leg
    cylinderModel₁.cover 0) cylinderModel₁.modelInclusion (cylinderModel₁.translationRelation.leg_zero_base
    cylinderModel₁.cover)
  let v := cylinderModel₂.extend.translations.patchSliceMapOfBase (cylinderModel₂.translationRelation.leg
    cylinderModel₂.cover 0) cylinderModel₂.modelInclusion (cylinderModel₂.translationRelation.leg_zero_base
    cylinderModel₂.cover)
  change (germFunctor).map j.localSlice ≫ conjugation.germBar.map ((germFunctor).map v) = (germFunctor).map w ≫
    (germFunctor).map m
  erw [conjugation.germBar_map,← Functor.map_comp,← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  erw [comp_arrow,comp_arrow,hm]
  exact j.leg_globalMap.symm

end BarMap
end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

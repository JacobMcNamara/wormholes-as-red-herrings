module

public import Wormholes.SourceLocalCylinderModel
public import Wormholes.SourceLocalBarShift
public import Wormholes.SourceLocalIntertwine
public import Wormholes.SourceTimeTranslationsBar

/-!
# Comparing the time translations with those of the conjugate 𝓧-manifold

The underlying products are related by a global diffeomorphism.
On the chosen neighborhood we also give an 𝓧-preserving local
diffeomorphism over it. The parameter map σ records the effect on time.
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

structure BarMap where
  modelIso : cylinderModel₁.modelSpacetime ≅ cylinderModel₂.modelSpacetime
  time : ∀ x, (cylinderModel₂.timeCoordinate.coordinates (modelIso.hom x)).1 =
    σ (cylinderModel₁.timeCoordinate.coordinates x).1
  equivariant : ∀ t, cylinderModel₁.timeCoordinate.timeTranslation t ≫ modelIso.hom = modelIso.hom ≫
    cylinderModel₂.timeCoordinate.timeTranslation (σ t)
  app : cylinderModel₁.ambient ⟶ conjugation.bar.obj cylinderModel₂.ambient
  base : app.base ≫ eqToHom (conjugation.base cylinderModel₂.ambient) ≫ cylinderModel₂.modelInclusion =
    cylinderModel₁.modelInclusion ≫ modelIso.hom
  intertwinesTranslations : ∀ {Y : sources.XManifold} {s : ℝ} {a b : Y ⟶ cylinderModel₁.ambient},
    cylinderModel₁.translationRelation.Translates s a b →
    cylinderModel₂.translationRelation.conjugateTranslates conjugation (σ s) (a ≫ app) (b ≫ app)

namespace BarMap
variable {cylinderModel₁ cylinderModel₂ conjugation σ} (j : cylinderModel₁.BarMap cylinderModel₂ conjugation σ)

def target (cylinderModel₂ : LocalCylinderModel sliceFunctor D P') (conjugation : sources.Conjugation) :=
    cylinderModel₂.extend.translations.bar conjugation

def baseMap : cylinderModel₁.modelSpacetime ⟶ (target cylinderModel₂ conjugation).ambient.base :=
  j.modelIso.hom ≫ eqToHom (conjugation.base (cylinderModel₂.translationRelation.total
    cylinderModel₂.cover)).symm

def localMap : cylinderModel₁.ambient ⟶ (target cylinderModel₂ conjugation).ambient := j.app ≫
    conjugation.bar.map (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0)

theorem baseMap_coord (x : cylinderModel₁.modelSpacetime.space) :
    (target cylinderModel₂ conjugation).coordinates (j.baseMap x) = cylinderModel₂.timeCoordinate.coordinates
      (j.modelIso.hom x) := by
  change cylinderModel₂.timeCoordinate.coordinates ((j.baseMap ≫ eqToHom (conjugation.base
    (cylinderModel₂.translationRelation.total cylinderModel₂.cover))).toFun x) = _
  unfold baseMap
  erw [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

theorem localMap_base : j.localMap.base = cylinderModel₁.modelInclusion ≫ j.baseMap := by
  change j.app.base ≫ (conjugation.bar.map (cylinderModel₂.translationRelation.leg cylinderModel₂.cover
    0)).base = _
  have he : (conjugation.bar.map (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0)).base =
      eqToHom (conjugation.base cylinderModel₂.ambient) ≫
        (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0).base ≫
        eqToHom (conjugation.base (cylinderModel₂.translationRelation.total cylinderModel₂.cover)).symm :=
    Functor.congr_hom conjugation.overBase (cylinderModel₂.translationRelation.leg cylinderModel₂.cover 0)
  rw [he,cylinderModel₂.translationRelation.leg_zero_base,← Category.assoc (eqToHom _),← Category.assoc,j.base,
    Category.assoc]
  rfl

theorem baseMap_timeTranslation (t : ℝ) :
    cylinderModel₁.timeCoordinate.timeTranslation t ≫ j.baseMap = j.baseMap ≫
      ((target cylinderModel₂ conjugation).timeTranslation (σ t)).base := by
  have he : ((target cylinderModel₂ conjugation).timeTranslation (σ t)).base =
      eqToHom (conjugation.base (cylinderModel₂.translationRelation.total cylinderModel₂.cover)) ≫
        (cylinderModel₂.translationRelation.timeTranslation cylinderModel₂.cover (σ t)).base ≫
        eqToHom (conjugation.base (cylinderModel₂.translationRelation.total cylinderModel₂.cover)).symm :=
    Functor.congr_hom conjugation.overBase (cylinderModel₂.translationRelation.timeTranslation
      cylinderModel₂.cover (σ t))
  unfold baseMap
  erw [he,cylinderModel₂.translationRelation.timeTranslation_base,Category.assoc,← Category.assoc
    (eqToHom _),eqToHom_trans,
    eqToHom_refl,Category.id_comp,← Category.assoc,j.equivariant,Category.assoc]

theorem intertwines : cylinderModel₁.translationRelation.Intertwines (target cylinderModel₂ conjugation) σ
    j.localMap := by
  intro Y s a b h
  have he := (cylinderModel₂.translationRelation.conjugateTranslates_iff conjugation cylinderModel₂.cover
    cylinderModel₂.hi (σ s) _ _).mp (j.intertwinesTranslations h)
  rw [Category.assoc,Category.assoc] at he
  unfold localMap
  erw [Category.assoc j.app]
  exact he

end BarMap
end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceLocalBarExtend
public import Wormholes.SourceCylinderModelDagger

/-!
# Extending the reflection at the distinguished slice

Fixing the slice and reversing the translation parameter determine
the reflected base point everywhere. The Hermitian identity is tested
on the original germ of spacetime.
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
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

universe b b'
variable {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']

namespace LocalCylinderModel
variable (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
  LocalCylinderModel sliceFunctor D P')
  (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)

structure Reflection extends cylinderModel₁.BarMap cylinderModel₁ conjugation (-(AddMonoidHom.id ℝ)) where
  fixed : ∀ x, (cylinderModel₁.timeCoordinate.coordinates x).1 = 0 → modelIso.hom x = x

namespace Reflection
variable {conjugation cylinderModel₁} (j : cylinderModel₁.Reflection conjugation)

theorem coord (x : cylinderModel₁.modelSpacetime.space) :
    cylinderModel₁.timeCoordinate.coordinates (j.modelIso.hom x) =
      (-(cylinderModel₁.timeCoordinate.coordinates x).1,(cylinderModel₁.timeCoordinate.coordinates x).2) := by
  let s := (cylinderModel₁.timeCoordinate.coordinates x).1
  let y := cylinderModel₁.timeCoordinate.timeTranslation (-s) x
  have hy : cylinderModel₁.timeCoordinate.coordinates y = (0,(cylinderModel₁.timeCoordinate.coordinates
    x).2) := by
    unfold y
    rw [cylinderModel₁.timeCoordinate.coord,neg_add_cancel]
  have ht : cylinderModel₁.timeCoordinate.timeTranslation s y = x := by
    apply cylinderModel₁.timeCoordinate.coordinates.injective
    rw [cylinderModel₁.timeCoordinate.coord,hy]
    simp [s]
  have he : j.modelIso.hom x = cylinderModel₁.timeCoordinate.timeTranslation (-s) y := by
    conv => lhs; rw [← ht]
    change (cylinderModel₁.timeCoordinate.timeTranslation s ≫ j.modelIso.hom).toFun y = _
    rw [j.equivariant,Spacetime.comp_apply,j.fixed y (congrArg Prod.fst hy)]
    rfl
  rw [he,cylinderModel₁.timeCoordinate.coord,hy,add_zero]

def extend : cylinderModel₁.extend.translations.Reflect conjugation where
  reflection := j.toBarMap.iso
  coord x := (j.toBarMap.coord x).trans (j.coord x)
  intertwine t := j.toBarMap.globalMap_timeTranslation t

theorem zeroSlice_extend : j.toBarMap.zeroSlice ≫ conjugation.germBar.map cylinderModel₁.zeroSliceIso.hom =
    cylinderModel₁.zeroSliceIso.hom ≫ j.extend.zeroSlice.hom :=
  j.toBarMap.zeroSlice_extend j.extend.zeroSliceIso.hom rfl

end Reflection

variable (hermitianData : Boundary.HermitianData Component) (eb : hermitianData.bar ⋙ sliceFunctor =
  sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
  (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

def Hermitian (j : cylinderModel₁.Reflection conjugation) : Prop :=
  post (componentGerm) cylinderModel₁.origin j.toBarMap.zeroSlice =
    daggerLeg (forgetArrowOfTime hermitianData sliceFunctor et) conjugation.germReflection (barComparison
      sliceFunctor conjugation hermitianData eb) cylinderModel₁.origin

theorem hermitian_extend (j : cylinderModel₁.Reflection conjugation)
    (hj : cylinderModel₁.Hermitian conjugation hermitianData eb et j) :
    cylinderModel₁.extend.Hermitian conjugation hermitianData eb et j.extend := by
  unfold CylinderModel.Hermitian
  unfold Hermitian at hj
  erw [cylinderModel₁.extend_origin,← post_comp cylinderModel₁.origin,← j.zeroSlice_extend,post_comp
    cylinderModel₁.origin,hj,daggerLeg_post]
  rfl

end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

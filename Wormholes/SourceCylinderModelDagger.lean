module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SourceGermOutgoingConjugation
public import Wormholes.SourceTimeTranslationsReflect
public import Wormholes.SpatialDaggerBoundaryMaps

/-!
# The dagger of a cylinder

For C_B(β), translate by −β and then reflect in the initial slice.
The resulting 𝓧-isomorphism exchanges the two boundary components.
The germ of the reflection at time zero must agree with the given
Hermitian structure. The argument uses no condition on its square.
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

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb

def Hermitian (j : cylinderModel.translations.Reflect conjugation) : Prop :=
  post (componentGerm) cylinderModel.origin j.zeroSlice.hom = daggerLeg (forgetTimeArrow)
    conjugation.germReflection (conjugationComparison) cylinderModel.origin

theorem cylinder_dagger [CompactSpace SpatialFactor] (r : hermitianData.HermitianLaws)
    (j : cylinderModel.translations.Reflect conjugation) (hj : cylinderModel.Hermitian conjugation
      hermitianData eb et j) (ht : 0 < t) :
    dagger hermitianData r (conjugationOnRegions) (cylinderModel.cylinder (reversesArrow) ht) =
      cylinderModel.cylinder (reversesArrow) ht := by
  have h := cylinderModel.origin_boundary (reversesArrow) ht
  have hd := (respectsConjugation sliceFunctor conjugation hermitianData eb).dagger_boundaryMaps
    (bar_reverseArrowOfTime sliceFunctor conjugation hermitianData eb et r) h
  unfold Hermitian at hj
  symm
  apply h.iso hd (j.cylinderRegion t)
  · erw [← post_comp,j.start ht,post_comp,hj,daggerLeg_post]
  · erw [← post_comp,j.finish ht,post_comp,hj,daggerLeg_post]

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

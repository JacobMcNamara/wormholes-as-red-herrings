module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SourceGermOutgoingConjugation
public import Wormholes.SourceTimeTranslationsConjugate
public import Wormholes.SpatialGluingConjugation

/-!
# Conjugation of positive cylinders from the time-zero comparison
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
variable (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb

universe b'
variable {P' : Type b'} [TopologicalSpace P']
  (cylinderModel₂ : CylinderModel sliceFunctor ((Boundary.map hermitianData.bar).obj B) P')

def CompatibleBar (j : cylinderModel₂.translations.Conjugate cylinderModel₁.translations conjugation) : Prop :=
  post (componentGerm) cylinderModel₂.origin j.zeroSlice.hom =
    ComponentMaps.conjugate conjugation.germReflection hermitianData.bar (componentGerm)
      (conjugationComparison) cylinderModel₁.origin

theorem cylinder_bar [CompactSpace SpatialFactor] [CompactSpace P'] (r : hermitianData.HermitianLaws)
    (j : cylinderModel₂.translations.Conjugate cylinderModel₁.translations conjugation)
      (hj : cylinderModel₁.CompatibleBar conjugation hermitianData eb cylinderModel₂ j) (ht : 0 < t) :
    Outward.bar hermitianData r (conjugationOnRegions) (cylinderModel₁.cylinder (reversesArrow) ht) =
      cylinderModel₂.cylinder (reversesArrow) ht := by
  have hb := (respectsConjugation sliceFunctor conjugation hermitianData eb).bar (bar_reverseArrowOfTime sliceFunctor
    conjugation hermitianData eb et r) (cylinderModel₁.origin_boundary (reversesArrow) ht)
  unfold CompatibleBar at hj
  symm
  apply (cylinderModel₂.origin_boundary (reversesArrow) ht).iso hb (j.cylinderRegion t)
  · erw [← post_comp,j.start ht,post_comp,hj,post_conjugate]
  · erw [← post_comp,j.finish ht,post_comp,hj,post_conjugate]

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

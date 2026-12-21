module

public import Wormholes.SourceGermBarComparison
public import Wormholes.SourceGermConjugateBoundary

/-!
# Conjugation on the presentation with all boundaries outgoing
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb

local notation "j" => barEntry (bar_future sliceFunctor conjugation hermitianData eb)
local notation "barFunctor" => Boundary.map hermitianData.bar

theorem barEntry_compatible (x : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor) :
    post (componentGerm) ((outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).boundaryMaps (j x))
      (𝟙 _) = ComponentMaps.pull (componentGerm) (𝟙 ((barFunctor).obj x.boundary))
      (ComponentMaps.conjugate conjugation.germReflection hermitianData.bar (componentGerm)
        (conjugationComparison) ((outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).boundaryMaps x)) :=
  (post_id _).trans (pull_id _ _).symm

def regionConjugation : RegionConjugation (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    (barFunctor) :=
  (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).regionConjugation hermitianData.bar
    conjugation.germReflection (conjugationComparison) (j) (fun _ => rfl) (fun _ => rfl)
    (barEntry_compatible sliceFunctor conjugation hermitianData eb)
    (barEntry_twice _ hermitianData.bar_sq (bar_twice sliceFunctor conjugation hermitianData eb))
      hermitianData.bar_sq conjugation.germBar_square

theorem respectsConjugation :
    (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.RespectsConjugation (hermitianData :=
      hermitianData) (regionConjugation sliceFunctor conjugation hermitianData eb) conjugation.germReflection
      (conjugationComparison) :=
  (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).respectsConjugation hermitianData
    conjugation.germReflection (conjugationComparison) (j) (fun _ => rfl) (fun _ => rfl)
    (barEntry_compatible sliceFunctor conjugation hermitianData eb)
    (barEntry_twice _ hermitianData.bar_sq (bar_twice sliceFunctor conjugation hermitianData eb))
      hermitianData.bar_sq conjugation.germBar_square

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceGermOutgoingConjugation
public import Wormholes.SourceGermCatalogueUnion
public import Wormholes.SourceGermClosedDagger
public import Wormholes.SourceGermPresentations
public import Wormholes.SourceTwistNaturality

/-!
# Disjoint union, conjugation and duality for 𝓧-bordisms

The two equalities for the underlying spatial 𝓧-manifolds express
compatibility with conjugation and reversal of the arrow of time.
Here we assume the equations for ρ and θ and naturality of θ across
all bordisms (3.23)–(3.24). We construct the geometric operations
on bordisms and identify the closed ones with 𝓧-isomorphism
classes of closed manifolds.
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

variable (sourceConjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ sourceConjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor sourceConjugation hermitianData eb

local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor sourceConjugation hermitianData eb
variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

def assembly : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Assembly (forgetTimeArrow) r
    (conjugationOnRegions) (Bordism.union sliceFunctor) where
  twistExtension := (twistExtends_iff_naturality hermitianData r.square).mpr ht
  unions := unions sliceFunctor
  closedUnderGluing := closed_under_gluing (reversesArrow)
  closedUnderSupertrace := closed_under_supertrace (reversesArrow)
  conjugation := sourceConjugation.germReflection
  conjugateBoundary := conjugationComparison
  compatible := bar_reverseArrowOfTime sliceFunctor sourceConjugation hermitianData eb et r
  respectsConjugation := respectsConjugation sliceFunctor sourceConjugation hermitianData eb

/-- The star depends on the chosen conjugation, so it is kept local. -/
@[instance_reducible] def classStar : Star sources.ClosedIsoClass := ⟨sourceConjugation.onClasses⟩

def closedModel :
    letI := classStar sourceConjugation
    (assembly sliceFunctor sourceConjugation hermitianData eb et r ht).ClosedModel sources.ClosedIsoClass := by
  letI := classStar sourceConjugation
  exact ⟨identify (reversesArrow),identify_initial (reversesArrow),identify_product (reversesArrow) _,
    identify_dagger (reversesArrow) r (respectsConjugation sliceFunctor sourceConjugation hermitianData eb)⟩

theorem presentation_value :
    letI := classStar sourceConjugation
    (closedSources (reversesArrow)).value (closedModel sliceFunctor sourceConjugation hermitianData eb et r
      ht) = sources.classOf :=
  funext fun i => funext fun x => closedSources_class (reversesArrow) i x

end Bordism

end Wormholes.Source.SmoothStack.GermRep

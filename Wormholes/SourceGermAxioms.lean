module

public import Wormholes.SourceGermPositivity
public import Wormholes.SourceAxiomsOnRepresentatives

/-!
# The partition function axioms for the geometric bordisms

The 𝓧-isomorphism classes, their quotient topology and the overlap
⟨M₁ | M₂⟩_Bord all come from 𝓧 and the unitary structure. We recover
the kinematic axioms and reflection positivity on representatives.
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

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb
variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

local notation "asmb" => assembly sliceFunctor conjugation hermitianData eb et r ht
local notation "model₀" => closedModel sliceFunctor conjugation hermitianData eb et r ht
local notation "glue" => Realization.Assembly.bordismGluing (asmb) (model₀)
local notation "closedManifolds" => closedSources (reversesArrow)
variable (structureTopology : sources.XStructureTopology) (ζ : ∀ i, sources.XStructureOnClosed i → ℂ)

theorem axioms_iff :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    (closedManifolds).Axioms (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization (forgetTimeArrow) r
      (conjugationOnRegions) (Bordism.union sliceFunctor) ζ ↔
      Kinematic conjugation structureTopology ζ ∧ ReflectionPositiveOnClasses conjugation ζ
        (glue).bordisms.reflection := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  refine ((closedManifolds).axioms_iff_onRepresentatives (model₀) ζ).trans ?_
  rw [presentation_value]
  exact axioms_on_representatives_iff conjugation structureTopology ζ _

theorem source_topology :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    GeometricAmplitude.finalTopology ((closedManifolds).value (model₀)) =
      GeometricAmplitude.finalTopology sources.classOf := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  rw [presentation_value]

end Bordism

end Wormholes.Source.SmoothStack.GermRep

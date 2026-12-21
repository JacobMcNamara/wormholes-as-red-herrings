module

public import Wormholes.SourceGermReconstruction
public import Wormholes.SourceGermTraceClass

/-!
# A local geometric criterion for thermal continuity

Only the 𝓧-structure on the closed manifold needs to vary continuously.
The cylinder charts and the chosen family coproduct may be different
at every positive duration.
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

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

local notation "asmb" => assembly sliceFunctor conjugation hermitianData eb et r ht
local notation "model₀" => closedModel sliceFunctor conjugation hermitianData eb et r ht
local notation "glue" => Realization.Assembly.bordismGluing (asmb) (model₀)
variable (structureTopology : sources.XStructureTopology) (ζ : ∀ i, sources.XStructureOnClosed i → ℂ)

open GeometricAmplitude Filter
open scoped Topology

/-- The closed 𝓧-manifold attached locally to the twisted quotient suffices.
Existence of such a local family is a separate geometric question. -/
theorem thermal_of_local_quotients :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    ∀ c : (glue).bordisms.Cylinders,
    (∀ (B : Boundary.{w} Component) (t : ℝ), 0 < t →
      ∃ (N : CompactBase.{u} smoothModel) (z : ℝ → sources.XStructureOnClosed N), ContinuousAt z t ∧
        ∀ᶠ s in 𝓝 t, ∀ hs : 0 < s, ∃ (X : sources.GermRep) (x y : BoundaryMaps sliceFunctor B X)
          (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)),
          (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents (forgetTimeArrow)
            (A := B) (B := B) (c.atTime B s hs) x y ∧
          ClosureClass (boundaryUnion.desc (ComponentMaps.pull (componentGerm)
            (Boundary.twist hermitianData.twistIso B) y))
            (boundaryUnion.desc x) (sources.classOf N (z s))) →
    letI := finalTopology sources.classOf
    c.Thermal := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  intro c h
  apply (thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology c).mp
  apply Realization.ClosedRepresentatives.thermal_of_local_lifts
  intro B t ht'
  obtain ⟨N,z,hz,he⟩ := h B t ht'
  refine ⟨N,z,hz,?_⟩
  filter_upwards [he] with s hs
  intro hp
  obtain ⟨X,x,y,boundaryUnion,hm,hq⟩ := hs hp
  rw [presentation_value]
  exact (positive_class_iff sliceFunctor conjugation hermitianData eb et r ht boundaryUnion (x := x)
    (y := y) hm ⟨N,z s⟩).mpr hq

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceGermAxioms
public import Wormholes.SourceThermalReconstruction

/-!
# Reconstruction from a groupoid-valued sheaf of 𝓧-structures

This intermediate theorem assumes the spatial 𝓧-manifolds with
Hermitian structures, the identities for ρ and θ, naturality of θ
on all bordisms, and positive cylinders satisfying the cutting,
covariance and thermal continuity conditions. We construct the
bordisms, their composition and the identification of closed
bordisms with 𝓧-isomorphism classes. The exported theorem constructs
the cylinders from local time translations.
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

local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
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

open GeometricAmplitude Realization.ClosedRepresentatives
universe y y'

theorem thermal_iff :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    ∀ c : (glue).bordisms.Cylinders, (closedManifolds).ClassThermal (model₀) c ↔
      letI := finalTopology sources.classOf
      c.Thermal := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  intro c
  unfold Realization.ClosedRepresentatives.ClassThermal
  rw [presentation_value]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reconstruction :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    ∀ (c : (glue).bordisms.Cylinders) (hc : (glue).Stable c)
      (htc : letI := finalTopology sources.classOf; c.Thermal),
      Kinematic conjugation structureTopology ζ → ReflectionPositiveOnClasses conjugation ζ
        (glue).bordisms.reflection →
        Reconstructed.{_,_,_,_,_,_,_,_,_,_,y,y'} (closedManifolds) (model₀) c hc
          ((thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology c).mpr htc) ζ := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  intro c hc htc hζ hp
  exact reconstruction_of_thermal (closedManifolds) (model₀) c hc
    ((thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology c).mpr htc)
    ((axioms_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology ζ).mpr ⟨hζ,hp⟩)

end Bordism

end Wormholes.Source.SmoothStack.GermRep

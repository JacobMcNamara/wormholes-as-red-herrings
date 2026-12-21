module

public import Wormholes.SourceProductCylinderTrace

/-!
# Reconstruction for products with time translations

Assume a compatible product ℝ × B for each spatial manifold with
Hermitian structure, the equations for ρ and θ and continuity of
the closed 𝓧-manifolds obtained by gluing with θ_B. We construct
the cylinders, prove the cutting property and check conjugation.
Theorem 1.1 uses local time translations and derives continuity of
the thermal classes separately.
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
universe b
variable {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}
namespace CylinderModels
variable (cylinderModels : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)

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

open GeometricAmplitude Realization.ClosedRepresentatives
universe y y'
variable (structureTopology : sources.XStructureTopology) (ζ : ∀ i, sources.XStructureOnClosed i → ℂ)

theorem class_thermal (h : cylinderModels.Thermal structureTopology) :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    (closedManifolds).ClassThermal (model₀) (cylinderModels.cylinders r ht) := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  exact (Bordism.thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology _).mpr
    ((cylinderModels.thermal_iff r ht structureTopology).mp h)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reconstruction (h : cylinderModels.Thermal structureTopology) :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    Kinematic conjugation structureTopology ζ → ReflectionPositiveOnClasses conjugation ζ
      (glue).bordisms.reflection →
      Reconstructed.{_,_,_,_,_,_,_,_,_,_,y,y'} (closedManifolds) (model₀) (cylinderModels.cylinders r ht)
        (cylinderModels.stable r ht) (cylinderModels.class_thermal r ht structureTopology h) ζ := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  exact Bordism.reconstruction.{_,_,_,_,_,_,_,_,y,y'} sliceFunctor conjugation hermitianData eb et r ht
    structureTopology ζ
    (cylinderModels.cylinders r ht) (cylinderModels.stable r ht)
      ((cylinderModels.thermal_iff r ht structureTopology).mp h)

end CylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

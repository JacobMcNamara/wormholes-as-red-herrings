module

public import Wormholes.SourceAtlasThermal

/-!
# Reconstruction using local time translations

The 𝓧-preserving local diffeomorphisms translating time may be
defined on different neighborhoods. Their agreement as germs suffices
to construct the cylinders. This intermediate theorem assumes the
equations for the Hermitian structures and continuity of the closed
𝓧-manifold classes in the ordinary trace. See `SourceHigherReconstruction`
for the deduction of this continuity from continuous descent.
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
namespace ShortTimeCylinderModels
variable (W : ShortTimeCylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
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

theorem class_thermal (h : W.Thermal structureTopology) :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    (closedManifolds).ClassThermal (model₀) (W.cylinders r ht) := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  exact (Bordism.thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology _).mpr
    ((W.thermal_iff r ht structureTopology).mp h)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reconstruction (h : W.Thermal structureTopology) :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    Kinematic conjugation structureTopology ζ → ReflectionPositiveOnClasses conjugation ζ
      (glue).bordisms.reflection →
      Reconstructed.{_,_,_,_,_,_,_,_,_,_,y,y'} (closedManifolds) (model₀) (W.cylinders r ht)
        (W.stable r ht) (W.class_thermal r ht structureTopology h) ζ := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  exact Bordism.reconstruction.{_,_,_,_,_,_,_,_,y,y'} sliceFunctor conjugation hermitianData eb et r ht
    structureTopology ζ
    (W.cylinders r ht) (W.stable r ht) ((W.thermal_iff r ht structureTopology).mp h)


end ShortTimeCylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

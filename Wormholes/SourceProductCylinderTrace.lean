module

public import Wormholes.SourceProductCylinderTraces
public import Wormholes.SourceGermThermalLifts

/-!
# S¹_β × B for a product with time translations (B.26)

Form the quotient of ℝ × B by translation through β > 0 with the
twist θ_B on the 𝓧-structure. The continuity condition here concerns
the resulting class of closed 𝓧-manifolds, before evaluating ζ.
Only the product, the twist and the topology enter this condition.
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

open GeometricAmplitude Filter
open scoped Topology
variable (structureTopology : sources.XStructureTopology)

def Thermal : Prop :=
  letI := structureTopology.onStructures
  letI := finalTopology sources.classOf
  ∀ B : Boundary.{w} Component, ∃ d : ℝ → sources.ClosedIsoClass, ContinuousOn d (Ioi 0) ∧
    ∀ t (h : 0 < t), ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
      (cylinderModels.model B).translations.finish h)
      ((cylinderModels.model B).translations.start h) (d t)

theorem thermal_iff :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    cylinderModels.Thermal structureTopology ↔ (cylinderModels.cylinders r ht).Thermal := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  constructor
  · intro h B
    obtain ⟨d,hd,hd'⟩ := h B
    apply hd.congr
    intro t hp
    dsimp only
    rw [Bordisms.Cylinders.cyl_pos _ _ _ hp]
    exact ((cylinderModels.positive_iff r ht B t hp _).mp (hd' t hp)).symm
  · intro h B
    refine ⟨_,h B,fun t hp => ?_⟩
    rw [Bordisms.Cylinders.cyl_pos _ _ _ hp]
    exact cylinderModels.positive r ht B t hp

omit [LocallyCompactSpace ModelSpace] in
theorem thermal_of_lifts :
    letI := structureTopology.onStructures
    (∀ (B : Boundary.{w} Component) (t : ℝ), 0 < t →
      ∃ (N : CompactBase.{u} smoothModel) (z : ℝ → sources.XStructureOnClosed N), ContinuousAt z t ∧
        ∀ᶠ s in 𝓝 t, ∀ hs : 0 < s,
          ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
            (cylinderModels.model B).translations.finish hs)
            ((cylinderModels.model B).translations.start hs) (sources.classOf N (z s))) →
    cylinderModels.Thermal structureTopology := by
  let _ := structureTopology.onStructures
  intro h B
  let good (t : ℝ) (hs : 0 < t) (closedClass : sources.ClosedIsoClass) :=
    ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
      (cylinderModels.model B).translations.finish hs)
      ((cylinderModels.model B).translations.start hs) closedClass
  have hex (t : ℝ) : ∃ closedClass, ∀ hs : 0 < t, good t hs closedClass := by
    by_cases ht : 0 < t
    · obtain ⟨N,z,_,he⟩ := h B t ht
      exact ⟨sources.classOf N (z t),he.self_of_nhds⟩
    · exact ⟨1,fun hs => (ht hs).elim⟩
  choose closedClass hd using hex
  refine ⟨closedClass,continuousOn_of_local_sources sources.classOf _ closedClass ?_,hd⟩
  intro t ht
  obtain ⟨N,z,hz,he⟩ := h B t ht
  refine ⟨N,z,hz.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with s hs h'
  exact (h' hs).unique (hd s hs)

end CylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

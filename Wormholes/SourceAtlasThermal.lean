module

public import Wormholes.SourceAtlasCylinders
public import Wormholes.SourceTimeLiftsTrace
public import Wormholes.SourceGermThermalLifts

/-!
# The 𝓧-isomorphism class of S¹_β × B from a time coordinate

One may choose the width of the neighborhood of the initial slice
separately for each β > 0. The resulting closed bordism always
represents tr_Bord(C_B(β)) by independence of that width.
Thus continuity of these classes is equivalent to the cylinder
hypothesis `Thermal`.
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


open GeometricAmplitude Filter
open scoped Topology
variable (structureTopology : sources.XStructureTopology)

def Thermal : Prop :=
  letI := structureTopology.onStructures
  letI := finalTopology sources.classOf
  ∀ B : Boundary.{w} Component, ∃ d : ℝ → sources.ClosedIsoClass, ContinuousOn d (Ioi 0) ∧
    ∀ t (h : 0 < t), ∃ a : (W.patch B).Width, (W.patch B).Trace a.pos a.bound hermitianData t h (d t)

theorem positive_iff (B : Boundary.{w} Component) (a : (W.patch B).Width) (t : ℝ) (h : 0 < t)
    (closedClass : sources.ClosedIsoClass) :
    letI := classStar conjugation
    (W.patch B).Trace a.pos a.bound hermitianData t h closedClass ↔ closedClass = (glue).bordisms.bordismTrace
      ((W.cylinders r ht).atTime B t h) := by
  let _ := classStar conjugation
  refine ((W.patch B).positive_iff a.pos a.bound conjugation hermitianData eb et r ht t h closedClass).trans ?_
  change closedClass = (glue).bordisms.bordismTrace (((W.patch B).onBand a).extend.cylinder (reversesArrow) h) ↔
    closedClass = (glue).bordisms.bordismTrace ((W.model B).cylinder (reversesArrow) h)
  rw [W.independence B a h]

theorem thermal_iff :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    W.Thermal structureTopology ↔ (W.cylinders r ht).Thermal := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  constructor
  · intro h B
    obtain ⟨d,hd,hd'⟩ := h B
    apply hd.congr
    intro t hp
    obtain ⟨a,k⟩ := hd' t hp
    dsimp only
    rw [Bordisms.Cylinders.cyl_pos _ _ _ hp]
    exact ((W.positive_iff r ht B a t hp _).mp k).symm
  · intro h B
    refine ⟨_,h B,fun t hp => ⟨W.width B,?_⟩⟩
    rw [Bordisms.Cylinders.cyl_pos _ _ _ hp]
    exact (W.positive_iff r ht B _ t hp _).mpr rfl

include r ht in
theorem thermal_of_lifts :
    letI := structureTopology.onStructures
    (∀ (B : Boundary.{w} Component) (t : ℝ), 0 < t →
      ∃ (N : CompactBase.{u} smoothModel) (z : ℝ → sources.XStructureOnClosed N), ContinuousAt z t ∧
        ∀ᶠ s in 𝓝 t, ∀ hs : 0 < s, ∃ a : (W.patch B).Width,
          (W.patch B).Trace a.pos a.bound hermitianData s hs (sources.classOf N (z s))) →
    W.Thermal structureTopology := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  intro h
  apply (W.thermal_iff r ht structureTopology).mpr
  apply (Bordism.thermal_iff sliceFunctor conjugation hermitianData eb et r ht structureTopology _).mp
  apply Realization.ClosedRepresentatives.thermal_of_local_lifts
  intro B t hp
  obtain ⟨N,z,hz,he⟩ := h B t hp
  refine ⟨N,z,hz,?_⟩
  filter_upwards [he] with s hs
  intro p
  obtain ⟨a,k⟩ := hs p
  rw [presentation_value]
  exact (W.positive_iff r ht B a s p _).mp k

end ShortTimeCylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

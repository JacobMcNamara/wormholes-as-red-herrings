module

public import Wormholes.SourceTimeLiftsRefine
public import Wormholes.SourceProductCylinderTraces

/-!
# Trace classes from a band of small time displacements

The ordinary trace inserts the boundary twist at the common boundary and the super-trace
glues the two slices directly. Both classes are independent of the width
used to extend the local time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Germ Outward

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B : Boundary.{w} Component}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace ShortTimeCylinderModel
variable (shortTimeModel : ShortTimeCylinderModel sliceFunctor B SpatialFactor) {u : ℝ} (hu : 0 < u)
  (hε : u + u ≤ shortTimeModel.ε)

def Trace (hermitianData : Boundary.HermitianData Component) (s : ℝ) (hs : 0 < s) (closedClass :
    sources.ClosedIsoClass) : Prop :=
  let V := (shortTimeModel.cylinderModel hu hε).extend
  ClosureClass ((V.sliceTwist hermitianData).hom ≫ V.translations.finish hs)
    (V.translations.start hs) closedClass

def Supertrace (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) : Prop :=
  let V := (shortTimeModel.cylinderModel hu hε).extend
  ClosureClass (V.translations.finish hs) (V.translations.start hs) closedClass

variable {v : ℝ} (hv : 0 < v) (hδ : v + v ≤ shortTimeModel.ε)
variable [CompactSpace SpatialFactor] [LocallyCompactSpace ModelSpace]
  (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
  (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "asmb" => assembly sliceFunctor conjugation hermitianData eb et r ht
local notation "model₀" => closedModel sliceFunctor conjugation hermitianData eb et r ht
local notation "glue" => Realization.Assembly.bordismGluing (asmb) (model₀)

theorem positive_iff (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) :
    letI := classStar conjugation
    shortTimeModel.Trace hu hε hermitianData s hs closedClass ↔
      closedClass = (glue).bordisms.bordismTrace ((shortTimeModel.cylinderModel hu hε).extend.cylinder
        (reversesArrow) hs) := by
  let _ := classStar conjugation
  let V := (shortTimeModel.cylinderModel hu hε).extend
  have h := positive_class sliceFunctor conjugation hermitianData eb et r ht V.boundaryUnion
    (x := V.boundaryMaps (V.translations.start hs)) (y := V.boundaryMaps (V.translations.finish hs))
      (V.cylinder_boundary (reversesArrow) hs)
  erw [V.desc_pull,V.desc_boundaryMaps] at h
  have p := (closure_pre_iso_iff V.zeroSliceIdentification).mp h
  unfold Trace
  exact ⟨fun k => k.unique p,fun e => e.symm ▸ p⟩

theorem supertrace_iff (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) :
    letI := classStar conjugation
    shortTimeModel.Supertrace hu hε s hs closedClass ↔
      closedClass = (glue).str ((shortTimeModel.cylinderModel hu hε).extend.cylinder (reversesArrow) hs) := by
  let _ := classStar conjugation
  let V := (shortTimeModel.cylinderModel hu hε).extend
  have h := supertrace_class sliceFunctor conjugation hermitianData eb et r ht V.boundaryUnion
    (x := V.boundaryMaps (V.translations.start hs)) (y := V.boundaryMaps (V.translations.finish hs))
      (V.cylinder_boundary (reversesArrow) hs)
  erw [V.desc_boundaryMaps,V.desc_boundaryMaps] at h
  have p := (closure_pre_iso_iff V.zeroSliceIdentification).mp h
  unfold Supertrace
  exact ⟨fun k => k.unique p,fun e => e.symm ▸ p⟩

include conjugation eb et r ht in
theorem trace_radius (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) :
    shortTimeModel.Trace hu hε hermitianData s hs closedClass ↔ shortTimeModel.Trace hv hδ hermitianData s hs
      closedClass := by
  let _ := classStar conjugation
  rw [shortTimeModel.positive_iff hu hε conjugation hermitianData eb et r ht, shortTimeModel.positive_iff hv
    hδ conjugation hermitianData eb et r ht,
    shortTimeModel.cylinder_radius hu hε hv (reversesArrow) hδ hs]

include conjugation eb et r ht in
theorem supertrace_radius (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) :
    shortTimeModel.Supertrace hu hε s hs closedClass ↔ shortTimeModel.Supertrace hv hδ s hs closedClass := by
  let _ := classStar conjugation
  rw [shortTimeModel.supertrace_iff hu hε conjugation hermitianData eb et r ht,
    shortTimeModel.supertrace_iff hv hδ conjugation hermitianData eb et r ht,
    shortTimeModel.cylinder_radius hu hε hv (reversesArrow) hδ hs]

end ShortTimeCylinderModel

end Wormholes.Source.SmoothStack.GermRep.Bordism

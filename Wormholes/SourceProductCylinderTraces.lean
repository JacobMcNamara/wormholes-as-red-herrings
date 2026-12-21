module

public import Wormholes.SourceCylindersFromProducts
public import Wormholes.SourceCylinderModelTwist
public import Wormholes.SourceGermClosureReindex
public import Wormholes.SourceGermTraceClass

/-!
# The two trace classes in product coordinates

The common boundary is the slice at time zero itself. The ordinary trace inserts
the given twist once before the outgoing translation. Both statements
are independent of any analytic continuity condition.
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

theorem positive (B : Boundary.{w} Component) (s : ℝ) (hs : 0 < s) :
    letI := classStar conjugation
    ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
      (cylinderModels.model B).translations.finish hs) ((cylinderModels.model B).translations.start hs)
      ((glue).bordisms.bordismTrace ((cylinderModels.cylinders r ht).atTime B s hs)) := by
  let _ := classStar conjugation
  let V := cylinderModels.model B
  have h := positive_class sliceFunctor conjugation hermitianData eb et r ht V.boundaryUnion
    (x := V.boundaryMaps (V.translations.start hs)) (y := V.boundaryMaps (V.translations.finish hs))
      (V.cylinder_boundary (reversesArrow) hs)
  erw [V.desc_pull,V.desc_boundaryMaps] at h
  exact (closure_pre_iso_iff V.zeroSliceIdentification).mp h

theorem supertrace (B : Boundary.{w} Component) (s : ℝ) (hs : 0 < s) :
    letI := classStar conjugation
    ClosureClass ((cylinderModels.model B).translations.finish hs)
      ((cylinderModels.model B).translations.start hs)
      ((glue).str ((cylinderModels.cylinders r ht).atTime B s hs)) := by
  let _ := classStar conjugation
  let V := cylinderModels.model B
  have h := supertrace_class sliceFunctor conjugation hermitianData eb et r ht V.boundaryUnion
    (x := V.boundaryMaps (V.translations.start hs)) (y := V.boundaryMaps (V.translations.finish hs))
      (V.cylinder_boundary (reversesArrow) hs)
  erw [V.desc_boundaryMaps,V.desc_boundaryMaps] at h
  exact (closure_pre_iso_iff V.zeroSliceIdentification).mp h

theorem positive_iff (B : Boundary.{w} Component) (s : ℝ) (hs : 0 < s) (closedClass : sources.ClosedIsoClass) :
    letI := classStar conjugation
    ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
      (cylinderModels.model B).translations.finish hs) ((cylinderModels.model B).translations.start hs)
      closedClass ↔
      closedClass = (glue).bordisms.bordismTrace ((cylinderModels.cylinders r ht).atTime B s hs) := by
  let _ := classStar conjugation
  exact ⟨fun h => h.unique (cylinderModels.positive r ht B s hs),fun h => h.symm ▸ cylinderModels.positive
    r ht B s hs⟩

end CylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

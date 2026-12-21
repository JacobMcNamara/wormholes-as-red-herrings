module

public import Wormholes.SourceGermAssembly
public import Wormholes.SourceGermSupertraceRelabel
public import Wormholes.SourceGermBoundaryMapsIso

/-!
# The two trace classes and the reflection form in the constructed geometry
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
local notation "germOf" => Functor.obj (germs sources)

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
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb
variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

local notation "asmb" => assembly sliceFunctor conjugation hermitianData eb et r ht
local notation "model₀" => closedModel sliceFunctor conjugation hermitianData eb et r ht
local notation "glue" => Realization.Assembly.bordismGluing (asmb) (model₀)
variable (structureTopology : sources.XStructureTopology) (ζ : ∀ i, sources.XStructureOnClosed i → ℂ)

variable (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))
  {x y : BoundaryMaps sliceFunctor B X} {f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B B}

theorem supertrace_class (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents
    (forgetTimeArrow) f x y) :
    letI := classStar conjugation
    ClosureClass (boundaryUnion.desc y) (boundaryUnion.desc x) ((glue).str f) :=
  closure_of_boundaryIdentifications (reversesArrow) boundaryUnion hf (boundaryIdentifications_of_represents
    (reversesArrow) (a := x) (b := y) hf)

theorem positive_class (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents
    (forgetTimeArrow) f x y) :
    letI := classStar conjugation
    ClosureClass (boundaryUnion.desc (ComponentMaps.pull (componentGerm)
      (Boundary.twist hermitianData.twistIso B) y)) (boundaryUnion.desc x)
      ((glue).bordisms.bordismTrace f) :=
  twisted_closure_of_boundaryIdentifications (reversesArrow) boundaryUnion r hf
    (boundaryIdentifications_of_represents (reversesArrow) (a := x) (b := y) hf)

theorem positive_class_iff (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents
    (forgetTimeArrow) f x y)
    (n : sources.ClosedXManifold) :
    letI := classStar conjugation
    sources.classOf n.1 n.2 = (glue).bordisms.bordismTrace f ↔
      ClosureClass (boundaryUnion.desc (ComponentMaps.pull (componentGerm)
        (Boundary.twist hermitianData.twistIso B) y)) (boundaryUnion.desc x)
        (sources.classOf n.1 n.2) := by
  let _ := classStar conjugation
  have e := positive_class sliceFunctor conjugation hermitianData eb et r ht boundaryUnion hf
  exact ⟨fun t => t.symm ▸ e,fun k => k.unique e⟩

theorem reflection_class (a b : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (Boundary.empty.{w} Component) B) :
    letI := classStar conjugation
    ∃ (X Y T : sources.GermRep) (v : BoundaryMaps sliceFunctor B X) (u : BoundaryMaps sliceFunctor B Y)
      (l : germOf X ⟶ germOf T)
        (s : germOf Y ⟶ germOf T) (n : sources.ClosedXManifold),
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents (forgetTimeArrow) b (nil
        (componentGerm) (germOf X)) v ∧
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents (forgetTimeArrow)
        (dagger hermitianData r (conjugationOnRegions) a) u (nil (componentGerm) (germOf Y)) ∧
      GluedRegions (boundaryUnion.desc v) (boundaryUnion.desc u) l s ∧ IsCompact T.carrier ∧ IsOpen T.carrier ∧
      Nonempty (germOf T ≅ (fullGerm sources).obj (sources.underlying n)) ∧
      sources.classOf n.1 n.2 = (glue).bordisms.reflection.overlap a b :=
  composite_class (reversesArrow) boundaryUnion (dagger hermitianData r (conjugationOnRegions) a) b

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceGermRepresentative
public import Wormholes.SourceGermGluingComponents
public import Wormholes.SpatialGluing
public import Wormholes.SpatialSupertrace
public import Mathlib.Topology.Clopen

/-!
# Gluing and taking the trace on 𝓧-isomorphism classes
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
namespace Bordism
universe z k w

section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

open Wormholes.Spatial Outward Outward.ComponentMaps Set

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

theorem boundaryImage_empty (a : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X) :
    boundaryImage a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro _ hx
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  exact PEmpty.elim i

theorem embedded_empty (a : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X) : Embedded a :=
  ⟨fun i => PEmpty.elim i, fun ⦃i⦄ => PEmpty.elim i⟩

theorem boundaryIdentifications_empty_iff (a b : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X) :
    BoundaryIdentifications a b ↔ IsCompact X.carrier ∧ IsOpen X.carrier := by
  constructor
  · intro h
    refine ⟨h.compact,IsClopen.isOpen (isClopen_iff_frontier_eq_empty.mpr ?_)⟩
    rw [h.boundary,boundaryImage_empty,boundaryImage_empty,union_empty]
  · rintro ⟨hc,ho⟩
    refine ⟨hc,embedded_empty a,embedded_empty b,fun i => PEmpty.elim i,fun i => PEmpty.elim i,?_,?_⟩
    · rw [boundaryImage_empty]
      exact disjoint_bot_left
    · rw [boundaryImage_empty,boundaryImage_empty,union_empty]
      exact isClopen_iff_frontier_eq_empty.mp ⟨hc.isClosed,ho⟩

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
include o

theorem closed_boundary (X : sources.GermRep) (hc : IsCompact X.carrier) (ho : IsOpen X.carrier) :
    ∃ f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData
      (Boundary.empty.{w} Component) (Boundary.empty.{w} Component),
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (nil
        (componentGerm) (germOf X)) (nil (componentGerm) (germOf X)) := by
  let a : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X := nil (componentGerm) (germOf X)
  exact exists_bordism o ((boundaryIdentifications_empty_iff a a).mpr ⟨hc,ho⟩)

theorem closed_representative (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)) :
    ∃ X : sources.GermRep, (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents
      forgetArrow f (nil (componentGerm) (germOf X)) (nil (componentGerm) (germOf X)) ∧
      IsCompact X.carrier ∧ IsOpen X.carrier := by
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications o f
  have hn (u : ComponentMaps (componentGerm) (Boundary.empty.{w} Component) (germOf X)) : u =
    nil (componentGerm) (germOf X) := funext fun i => PEmpty.elim i
  refine ⟨X,?_,(boundaryIdentifications_empty_iff a b).mp h⟩
  erw [hn a,hn b] at hf
  exact hf

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

open Wormholes.Spatial Outward Outward.ComponentMaps Set

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
include o

theorem closed_under_gluing [LocallyCompactSpace ModelSpace] :
    (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.ClosedUnderGluing forgetArrow := by
  intro B D R g f
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨Y,c,d,hg,k⟩ := exists_boundaryIdentifications o g
  let q := family (boundaryComponents sliceFunctor D)
  obtain ⟨T,l,r,m,hm⟩ := h.exists_gluing q k
  obtain ⟨z,hz⟩ := exists_bordism o hm
  exact ⟨z,germOf X,germOf Y,a,b,c,d,boundaryPushout q (b := b) (c := c) m.gluingSquare,hf,hg,hz⟩

theorem closed_under_supertrace [LocallyCompactSpace ModelSpace] :
    (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.ClosedUnderSupertrace forgetArrow := by
  intro D f
  obtain ⟨X,x,y,hf,h⟩ := exists_boundaryIdentifications o f
  let q := family (boundaryComponents sliceFunctor D)
  obtain ⟨T,m,p,ht,hu⟩ := h.close q
  obtain ⟨z,hz⟩ := closed_boundary.{u,v,h,v',u',z,k,w} o T ht hu
  exact ⟨z,germOf X,x,y,loopCone q (x := x) (y := y) p,hf,hz⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep

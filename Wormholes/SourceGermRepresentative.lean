module

public import Wormholes.SourceGermCatalogue
public import Wormholes.SourceGermOutward
public import Wormholes.SpatialBordismIsoClasses

/-!
# When two representatives give the same 𝓧-bordism

A compact region with incoming and outgoing boundary identifications
defines a bordism (`exists_bordism`). Every bordism has such a
representative (`exists_boundaryIdentifications`). Two give the same
bordism precisely when an 𝓧-isomorphism of germs along the regions
preserves both boundary identifications (`eq_iff`).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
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

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
include o

theorem exists_bordism {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
    (h : BoundaryIdentifications a b) :
    ∃ f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData B D,
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (M :=
        germOf X) a b :=
  ((outgoing_iff o (a := a) (b := b)).mpr h).represents

theorem exists_boundaryIdentifications (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D) :
    ∃ (X : sources.GermRep) (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X),
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (M :=
        germOf X) a b ∧ BoundaryIdentifications a b := by
  obtain ⟨X,x,hx,h⟩ := has_outgoing (B := D.sum (hermitianData.dual B)) f
  let v : ComponentMaps (componentGerm) (D.sum (hermitianData.dual B)) (germOf X) := x
  refine ⟨X,forgetArrow.outgoing (A := B) (ComponentMaps.right (componentGerm) v),ComponentMaps.left
    (componentGerm) v,?_,?_⟩
  · unfold Realization.Represents
    erw [forgetArrow.in_out,join_split]
    exact hx
  · apply (outgoing_iff o).mp
    erw [forgetArrow.in_out,join_split]
    exact h

omit o in
theorem eq_iff {f g : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData B D}
    {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X} {c : BoundaryMaps sliceFunctor B Y}
      {d : BoundaryMaps sliceFunctor D Y}
    (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (M :=
      germOf X) a b)
    (hg : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow g (M :=
      germOf Y) c d) :
    f = g ↔ ∃ e : germOf X ≅ germOf Y, post (componentGerm) (A := B) a e.hom = c ∧ post (componentGerm)
      (A := D) b e.hom = d :=
  hf.eq_iff hg

end Bordism

end Wormholes.Source.SmoothStack.GermRep

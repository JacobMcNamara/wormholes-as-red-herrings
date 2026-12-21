module

public import Wormholes.SourceGermOverlap
public import Wormholes.SpatialSupertrace

/-!
# Changing one boundary identification before gluing the ends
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
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable {x y : BoundaryMaps sliceFunctor B X} (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

include o in
theorem BoundaryIdentifications.pull_outgoing (h : BoundaryIdentifications x y) (p : B ⟶ B) :
    BoundaryIdentifications x (sliceFunctor := sliceFunctor) (D := B) (ComponentMaps.pull (componentGerm) p
      y) := by
  have v := ((outgoing_iff o (a := x) (b := y)).mpr h).relabel
    (Boundary.paired p (𝟙 (hermitianData.dual B)))
  apply (outgoing_iff o).mp
  erw [pull_pair,pull_id] at v
  exact v

variable [LocallyCompactSpace ModelSpace] (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))
  {f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData B B}

theorem closure_of_boundaryIdentifications (hf : (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).realization.Represents forgetArrow f x y) (h : BoundaryIdentifications x y) :
    ClosureClass (boundaryUnion.desc y) (boundaryUnion.desc x)
      ((identify.{u,v,h,v',u',z,k,w} o) (Realization.ClosedUnderSupertrace.supertrace (closed_under_supertrace
        o) f)) := by
  obtain ⟨T,m,p,_,_⟩ := h.close boundaryUnion
  have hc := (Realization.ClosedUnderSupertrace.isSupertrace (closed_under_supertrace o) f).on_cone hf
    (loopCone boundaryUnion (x := x) (y := y) p)
  obtain ⟨n,hn,he⟩ := identifies o hc
  exact ⟨T,m,p,n,hn,he⟩

/-- The output of the representative is precomposed by the twist θ.
The input germ is unchanged. This determines the ordinary trace. -/
theorem twisted_closure_of_boundaryIdentifications (r : hermitianData.HermitianLaws)
    (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f x y)
      (h : BoundaryIdentifications x y) :
    ClosureClass (boundaryUnion.desc (ComponentMaps.pull (componentGerm)
      (Boundary.twist hermitianData.twistIso B) y)) (boundaryUnion.desc x)
      ((identify.{u,v,h,v',u',z,k,w} o) (Realization.ClosedUnderSupertrace.supertrace (closed_under_supertrace o)
        (relabelOutgoing hermitianData (Boundary.twist hermitianData.twistIso B) f))) := by
  let t := Boundary.twist hermitianData.twistIso B
  have ht : t ≫ t = 𝟙 B := Boundary.twist_invol hermitianData.twistIso (fun i => Iso.ext (r.square i)) B
  have e : ComponentMaps.pull (componentGerm) t (ComponentMaps.pull (componentGerm) t y) = y := by
    erw [← pull_comp,ht,pull_id]
  exact closure_of_boundaryIdentifications o boundaryUnion (hf.relabelOutgoing t _ e) (h.pull_outgoing o t)

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceGermClosedProduct

/-!
# Geometric representatives of overlaps and traces

For a composite ∅ ⟶ B ⟶ ∅ or a super-trace, the closed
𝓧-manifold is obtained by gluing with the specified boundary maps.
We may use any disjoint union representing the components of B.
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

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

theorem identifies {f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)} {U :
    (shrink sources).Localization}
    (hf : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (nil
      (componentGerm) U) (nil (componentGerm) U)) :
    ∃ n : sources.ClosedXManifold, Nonempty (U ≅ (fullGerm sources).obj (sources.underlying n)) ∧
      sources.classOf n.1 n.2 = (identify.{u,v,h,v',u',z,k,w} o) f := by
  obtain ⟨n,rfl⟩ := full_representative o f
  obtain ⟨e,_⟩ := hf.compare (ofPresentation_boundary o n)
  exact ⟨n,⟨e⟩,(identify_presentation o n).symm⟩

variable [LocallyCompactSpace ModelSpace]
  (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))

theorem composite_class
    (g : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData B
      (Boundary.empty.{w} Component)) (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
      sliceFunctor).restriction hermitianData (Boundary.empty.{w} Component) B) :
    ∃ (X Y T : sources.GermRep) (b : BoundaryMaps sliceFunctor B X) (c : BoundaryMaps sliceFunctor B Y)
      (l : germOf X ⟶ germOf T)
        (r : germOf Y ⟶ germOf T) (n : sources.ClosedXManifold),
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (nil
        (componentGerm) (germOf X)) b ∧
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow g c (nil
        (componentGerm) (germOf Y)) ∧
      GluedRegions (boundaryUnion.desc b) (boundaryUnion.desc c) l r ∧ IsCompact T.carrier ∧ IsOpen T.carrier ∧
      Nonempty (germOf T ≅ (fullGerm sources).obj (sources.underlying n)) ∧
      sources.classOf n.1 n.2 = (identify.{u,v,h,v',u',z,k,w} o) (Realization.ClosedUnderGluing.compose
        (closed_under_gluing o) g f) := by
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨Y,c,d,hg,k⟩ := exists_boundaryIdentifications o g
  have ea : a = nil (componentGerm) (germOf X) := funext fun i => PEmpty.elim i
  have ed : d = nil (componentGerm) (germOf Y) := funext fun i => PEmpty.elim i
  subst a d
  obtain ⟨T,l,r,m,hm⟩ := h.exists_gluing boundaryUnion k
  have hc := (Realization.ClosedUnderGluing.isComposite (closed_under_gluing o) g f).on_cone hf hg
    (boundaryPushout boundaryUnion (b := b) (c := c) m.gluingSquare)
  rw [post_nil,post_nil] at hc
  obtain ⟨n,hn,he⟩ := identifies o hc
  exact ⟨X,Y,T,b,c,l,r,n,hf,hg,m,hm.compact,((boundaryIdentifications_empty_iff _ _).mp hm).2,hn,he⟩

theorem loop_class (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData B B) :
    ∃ (X : sources.GermRep) (x y : BoundaryMaps sliceFunctor B X),
      (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f x y ∧
      BoundaryIdentifications x y ∧ ClosureClass (boundaryUnion.desc y) (boundaryUnion.desc x)
        ((identify.{u,v,h,v',u',z,k,w} o) (Realization.ClosedUnderSupertrace.supertrace
          (closed_under_supertrace o) f)) := by
  obtain ⟨X,x,y,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨T,m,p,_,_⟩ := h.close boundaryUnion
  have hc := (Realization.ClosedUnderSupertrace.isSupertrace (closed_under_supertrace o) f).on_cone hf
    (loopCone boundaryUnion (x := x) (y := y) p)
  obtain ⟨n,hn,he⟩ := identifies o hc
  exact ⟨X,x,y,hf,h,T,m,p,n,hn,he⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep

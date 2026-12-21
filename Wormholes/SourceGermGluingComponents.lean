module

public import Wormholes.SourceGermRemainingBoundary
public import Wormholes.SourceGermFamily
public import Wormholes.SpatialBoundaryCoequalizer

/-!
# Gluing along all the components of a common boundary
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

variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
  {c : BoundaryMaps sliceFunctor D Y} {d : BoundaryMaps sliceFunctor R Y}
  (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor D))

def boundaryPushout {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T}
    (p : IsPushout (boundaryUnion.desc b) (boundaryUnion.desc c) l r) :
    BoundaryPushout (componentFunctor := componentGerm) (A := D) (M := germOf X) (N := germOf Y) b c where
  apex := germOf T
  leftMap := l
  rightMap := r
  match_ends := by
    funext i
    change b i ≫ l = c i ≫ r
    rw [← boundaryUnion.leg_desc b i,← boundaryUnion.leg_desc c i,Category.assoc,Category.assoc,p.w]
  universal := by
    intro U f g hfg
    have he : boundaryUnion.desc b ≫ f = boundaryUnion.desc c ≫ g := by
      apply boundaryUnion.ext
      intro i
      rw [← Category.assoc,← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc]
      exact congrFun hfg i
    obtain ⟨m,hl,hr⟩ := p.exists_desc f g he
    exact ⟨m,⟨hl,hr⟩,fun _ h => p.hom_ext (h.1.trans hl.symm) (h.2.trans hr.symm)⟩

theorem BoundaryIdentifications.exists_gluing [LocallyCompactSpace ModelSpace]
    (h : BoundaryIdentifications a b) (k : BoundaryIdentifications c d) :
    ∃ (T : sources.GermRep) (l : germOf X ⟶ germOf T) (r : germOf Y ⟶ germOf T),
      GluedRegions (boundaryUnion.desc b) (boundaryUnion.desc c) l r ∧ BoundaryIdentifications (along a l)
        (along d r) := by
  obtain ⟨T,ht,l,r,p⟩ := GermRep.exists_gluing boundaryUnion.apex.sides (boundaryUnion.desc b) (boundaryUnion.desc c)
    boundaryUnion.apex.compact h.compact k.compact
    (boundaryUnion.injective_desc b h.outgoingEmbedded.inj h.outgoingEmbedded.disjoint)
    (boundaryUnion.injective_desc c k.incomingEmbedded.inj k.incomingEmbedded.disjoint)
    (boundaryUnion.future_desc b h.outgoing) (boundaryUnion.past_desc c k.incoming)
  exact ⟨T,l,r,p,h.exterior boundaryUnion k ht p⟩

variable {x y : BoundaryMaps sliceFunctor D X}

/-- The coequalizer takes the supplied input and output boundary identifications.
There is no change to either boundary identification inside this operation. -/
def loopCone {m : germOf X ⟶ germOf T} (p : SelfGluingCoequalizer (boundaryUnion.desc y)
    (boundaryUnion.desc x) m) :
    BoundaryCoequalizer (componentFunctor := componentGerm) (A := D) (M := germOf X) x y where
  apex := germOf T
  map := m
  match_ends := by
    funext i
    change x i ≫ m = y i ≫ m
    rw [← boundaryUnion.leg_desc x i,← boundaryUnion.leg_desc y i,Category.assoc,Category.assoc,p.agree]
  universal := by
    intro U f hf
    apply p.universal
    apply boundaryUnion.ext
    intro i
    rw [← Category.assoc,← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc]
    exact (congrFun hf i).symm

theorem BoundaryIdentifications.close [LocallyCompactSpace ModelSpace] (h : BoundaryIdentifications x y) :
    ∃ (T : sources.GermRep) (m : germOf X ⟶ germOf T), SelfGluingCoequalizer (boundaryUnion.desc y)
      (boundaryUnion.desc x) m ∧
      IsCompact T.carrier ∧ IsOpen T.carrier := by
  obtain ⟨hm,hf⟩ := opposite_sides boundaryUnion.apex.sides
    (boundaryUnion.future_desc y h.outgoing) (boundaryUnion.past_desc x h.incoming)
  have hd := h.separate.symm
  have hx : spatialImage (boundaryUnion.desc x) = boundaryImage x := boundaryUnion.image_desc x
  have hy : spatialImage (boundaryUnion.desc y) = boundaryImage y := boundaryUnion.image_desc y
  rw [← hx,← hy] at hd
  obtain ⟨T,ht,m,p⟩ := hm.selfGluingCoequalizer boundaryUnion.apex.compact h.compact
    (boundaryUnion.injective_desc y h.outgoingEmbedded.inj h.outgoingEmbedded.disjoint)
    (boundaryUnion.injective_desc x h.incomingEmbedded.inj h.incomingEmbedded.disjoint) (disjoint_points.mp hd)
  exact ⟨T,m,p,ht,p.open_carrier hf (by rw [hx,hy,union_comm,h.boundary])⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceBoundaryMaps
public import Wormholes.SourceGermRemainingBoundarySides

/-!
# Boundary identifications retained after gluing two compact regions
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

/-- Composing a family with an inclusion of its region. -/
abbrev along (a : BoundaryMaps sliceFunctor B X) (l : germOf X ⟶ germOf T) : BoundaryMaps sliceFunctor B T :=
  fun i => a i ≫ l

theorem boundaryImage_along (a : BoundaryMaps sliceFunctor B X) (l : germOf X ⟶ germOf T)
    (z : T.ambient.base.space) :
    z ∈ boundaryImage (along a l) ↔
      ∃ x : X.carrier, x.val ∈ boundaryImage a ∧ (point l x).val = z := by
  constructor
  · intro hz
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hz
    refine ⟨point (a i) y,boundaryImage_mem a i ⟨y,rfl⟩,?_⟩
    exact congrArg Subtype.val (point_comp (a i) l y).symm
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,y,e⟩ := mem_iUnion.mp hx
    have he : point (a i) y = x := Subtype.ext e
    rw [← he]
    exact boundaryImage_mem (along a l) i ⟨y,congrArg Subtype.val (point_comp (a i) l y)⟩

theorem remaining_eq {a : BoundaryMaps sliceFunctor B X} {p : germOf S ⟶ germOf X}
    (h : frontier X.carrier = boundaryImage a ∪ spatialImage p)
    (hd : Disjoint (boundaryImage a) (spatialImage p)) (l : germOf X ⟶ germOf T) :
    remaining p l = boundaryImage (along a l) := by
  ext z
  rw [boundaryImage_along]
  constructor
  · rintro ⟨x,hx,hn,e⟩
    rw [h] at hx
    exact ⟨x,hx.resolve_right hn,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,by rw [h]; exact Or.inl hx,disjoint_left.mp hd hx,e⟩

variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
  {c : BoundaryMaps sliceFunctor D Y} {d : BoundaryMaps sliceFunctor R Y}

theorem BoundaryIdentifications.exterior (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor D))
    (h : BoundaryIdentifications a b) (k : BoundaryIdentifications c d)
    {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T} (ht : IsCompact T.carrier)
    (m : GluedRegions (boundaryUnion.desc b) (boundaryUnion.desc c) l r) : BoundaryIdentifications (along a l)
      (along d r) := by
  have hl : remaining (boundaryUnion.desc b) l = boundaryImage (along a l) :=
    remaining_eq (by rw [boundaryUnion.image_desc b]; exact h.boundary)
      (by rw [boundaryUnion.image_desc b]; exact h.separate) l
  have hr : remaining (boundaryUnion.desc c) r = boundaryImage (along d r) :=
    remaining_eq (by rw [boundaryUnion.image_desc c,union_comm]; exact k.boundary)
      (by rw [boundaryUnion.image_desc c]; exact k.separate.symm) r
  have dl : Disjoint (boundaryImage (along a l)) (spatialImage r) := by
    rw [← hl]
    exact remaining_avoids fun x y e => (m.meet x y e).imp fun _ h => h.1
  have dr : Disjoint (boundaryImage (along d r)) (spatialImage l) := by
    rw [← hr]
    exact remaining_avoids fun y x e => (m.meet x y e.symm).imp fun _ h => h.2
  have fill := (opposite_sides boundaryUnion.apex.sides (boundaryUnion.future_desc b h.outgoing)
    (boundaryUnion.past_desc c k.incoming)).2
  have hf := m.frontier_eq h.compact k.compact ht fill
  rw [hl,hr] at hf
  exact ⟨ht,h.incomingEmbedded.post m.left,k.outgoingEmbedded.post m.right,
    fun i => (h.incoming i).post h.compact k.compact m.left m.cover
      (dl.mono_left (boundaryImage_mem (along a l) i)),
    fun j => (k.outgoing j).post k.compact h.compact m.right (fun t => (m.cover t).symm)
      (dr.mono_left (boundaryImage_mem (along d r) j)),hf.2,hf.1⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep

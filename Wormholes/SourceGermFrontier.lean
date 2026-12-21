module

public import Wormholes.SourceGermBoundary
public import Wormholes.SourceGermInteriorComplement

/-!
# The boundary of the region obtained by gluing

The parts of the two boundaries that remain are embedded disjointly.
Off the other compact region, each embedding reflects interior
points. At the common boundary the two regions together fill a
neighborhood, so these points become interior points.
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

theorem remaining_avoids {p : germOf S ⟶ germOf X} {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (hm : ∀ (x : X.carrier) (y : Y.carrier), point i x = point j y →
      ∃ z, point p z = x) :
    Disjoint (remaining p i) (spatialImage j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,hx,rfl⟩ ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hm x y (Subtype.ext hy.symm)
  exact hx ⟨z,congrArg Subtype.val hz⟩

theorem remaining_subset {p : germOf S ⟶ germOf X} {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hi : Function.Injective (point i))
    (hc : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t))
    (hm : ∀ (x : X.carrier) (y : Y.carrier), point i x = point j y →
      ∃ z, point p z = x) : remaining p i ⊆ frontier T.carrier := by
  rintro _ ⟨x,hf,hn,rfl⟩
  apply (mem_frontier_iff_notMem_interior (point i x).property).mpr
  intro hu
  exact hf.2 (reflects_interior hx hy hi hc x
    (Set.disjoint_left.mp (remaining_avoids hm) ⟨x,hf,hn,rfl⟩) hu)

theorem GluedRegions.frontier_eq {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y} {i : germOf X ⟶ germOf T}
    {j : germOf Y ⟶ germOf T}
    (h : GluedRegions p q i j) (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (ht : IsCompact T.carrier) (fill : Fills p q) :
    frontier T.carrier = remaining p i ∪ remaining q j ∧
      Disjoint (remaining p i) (remaining q j) := by
  have hl (x : X.carrier) (y : Y.carrier) (e : point i x = point j y) :
      ∃ z, point p z = x := (h.meet x y e).imp fun _ he => he.1
  have hr (y : Y.carrier) (x : X.carrier) (e : point j y = point i x) :
      ∃ z, point q z = y := (h.meet x y e.symm).imp fun _ he => he.2
  refine ⟨Set.Subset.antisymm (frontier_subset h ht fill) (Set.union_subset
    (remaining_subset hx hy h.left h.cover hl)
    (remaining_subset hy hx h.right (fun t => (h.cover t).symm) hr)),?_⟩
  apply (remaining_avoids hl).mono_right
  rintro _ ⟨y,_,_,rfl⟩
  exact ⟨y,rfl⟩

theorem frontier_gluing [LocallyCompactSpace ModelSpace] (u : Sides S.carrier)
    (p : germOf S ⟶ germOf X) (q : germOf S ⟶ germOf Y)
    (hs : IsCompact S.carrier) (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hp : Function.Injective (point p)) (hq : Function.Injective (point q))
    (outgoing : OmitsSide p u.future) (incoming : OmitsSide q u.past) :
    ∃ (T : sources.GermRep) (_ : IsCompact T.carrier) (i : germOf X ⟶ germOf T) (j : germOf Y ⟶ germOf T),
      GluedRegions p q i j ∧ frontier T.carrier = remaining p i ∪ remaining q j ∧
        Disjoint (remaining p i) (remaining q j) := by
  obtain ⟨T,ht,i,j,h⟩ := exists_gluing u p q hs hx hy hp hq outgoing incoming
  exact ⟨T,ht,i,j,h,h.frontier_eq hx hy ht (opposite_sides u outgoing incoming).2⟩

end Wormholes.Source.SmoothStack.GermRep

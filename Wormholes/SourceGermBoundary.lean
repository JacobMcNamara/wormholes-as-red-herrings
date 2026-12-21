module

public import Wormholes.SourceGermClosure
public import Wormholes.SourceGermSide

/-!
# Gluing a future boundary to a past boundary (§3.1)

On the common spatial manifold B, the region on the incoming side
of the gluing occupies the past of B and the other region occupies
the future. The two boundary identifications may be represented on
different neighborhoods of B. After gluing, B lies in the interior.
If all boundary components are glued we obtain a closed 𝓧-manifold
well defined up to 𝓧-isomorphism.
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

theorem exists_gluing [LocallyCompactSpace ModelSpace] (u : Sides S.carrier)
    (f : germOf S ⟶ germOf X) (g : germOf S ⟶ germOf Y)
    (hs : IsCompact S.carrier) (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (outgoing : OmitsSide f u.future) (incoming : OmitsSide g u.past) :
    HasGluing f g :=
  (opposite_sides u outgoing incoming).1.hasGluing hs hx hy hf hg

theorem existsUnique_closed_gluing {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {S X : sources.GermRep}
    [LocallyCompactSpace ModelSpace] (u : Sides S.carrier)
    (f g : (germs sources).obj S ⟶ (germs sources).obj X) (hs : IsCompact S.carrier) (hx : IsCompact X.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (dis : Disjoint (Set.range (point f)) (Set.range (point g)))
    (outgoing : OmitsSide f u.future) (incoming : OmitsSide g u.past)
    (ends : frontier X.carrier ⊆ spatialImage f ∪ spatialImage g) :
    ∃! c : sources.ClosedIsoClass, ClosureClass f g c := by
  obtain ⟨hm,hu⟩ := opposite_sides u outgoing incoming
  exact closure_unique f g hs hx hf hg dis hm hu ends

/-- Points in the image of the boundary components that remain after gluing. -/
def remaining (p : germOf S ⟶ germOf X) (i : germOf X ⟶ germOf T) : Set T.ambient.base.space :=
  {z | ∃ x : X.carrier, x.val ∈ frontier X.carrier ∧
    x.val ∉ spatialImage p ∧ (point i x).val = z}

theorem from_remaining {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y} {i : germOf X ⟶ germOf T}
    {j : germOf Y ⟶ germOf T}
    (e : p ≫ i = q ≫ j) (fill : Fills p q) (x : X.carrier)
    (hx : (point i x).val ∈ frontier T.carrier) :
    (point i x).val ∈ remaining p i := by
  refine ⟨x,(mem_frontier_iff_notMem_interior x.property).mpr
    (fun hi => hx.2 (point_interior i x hi)),?_,rfl⟩
  rintro ⟨z,hz⟩
  have he : point p z = x := Subtype.ext hz
  apply hx.2
  rw [← he,← point_comp]
  exact fill.interior e z

theorem frontier_subset {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y} {i : germOf X ⟶ germOf T}
    {j : germOf Y ⟶ germOf T}
    (h : GluedRegions p q i j) (ht : IsCompact T.carrier) (fill : Fills p q) :
    frontier T.carrier ⊆ remaining p i ∪ remaining q j := by
  intro t hfront
  let z : T.carrier := ⟨t,ht.isClosed.frontier_subset hfront⟩
  rcases h.cover z with ⟨x,hx⟩|⟨y,hy⟩
  · left
    change z.val ∈ _
    rw [← hx]
    exact from_remaining h.gluingSquare.commutes fill x (by rw [hx]; exact hfront)
  · right
    change z.val ∈ _
    rw [← hy]
    obtain ⟨D,s,hs,a,b,ha,hb,hf⟩ := fill
    have k : Fills q p := ⟨D,s,hs,b,a,hb,ha,fun x => (hf x).symm⟩
    exact from_remaining h.gluingSquare.commutes.symm k y (by rw [hy]; exact hfront)

end Wormholes.Source.SmoothStack.GermRep

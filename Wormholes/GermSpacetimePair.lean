module

public import Wormholes.GermClosedPair
public import Wormholes.GermSpacetimeGluingComponents

/-!
# A closed cover of the glued region

On the underlying compact subsets, all four maps of the gluing
square are closed embeddings. The images of the two regions
cover their union and meet in the image of the common boundary,
also when this boundary is empty.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory StructuredRegion

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {D U V Q : StructuredRegion action} {f : D ⟶ U} {g : D ⟶ V} {l : U ⟶ Q} {r : V ⟶ Q}

theorem pair_of_cover (hf : Function.Injective (Region.point f.val))
    (hg : Function.Injective (Region.point g.val)) (e : Result f g l r)
    (h : ∀ x, (∃ y, Region.point l.val y = x) ∨ (∃ y, Region.point r.val y = x)) :
    ClosedPair (Region.point f.val) (Region.point g.val)
      (Region.point l.val) (Region.point r.val) := by
  let : CompactSpace D.region.carrier := isCompact_iff_compactSpace.mp D.region.compact
  let : CompactSpace U.region.carrier := isCompact_iff_compactSpace.mp U.region.compact
  let : CompactSpace V.region.carrier := isCompact_iff_compactSpace.mp V.region.compact
  have hw (z : D.region.carrier) :
      Region.point l.val (Region.point f.val z) = Region.point r.val (Region.point g.val z) := by
    rw [← Region.point_comp, ← Region.point_comp, ← comp_val, ← comp_val, e.pushout.w]
  refine ⟨(Region.point_continuous _).isClosedEmbedding hf,
    (Region.point_continuous _).isClosedEmbedding hg,
    (Region.point_continuous _).isClosedEmbedding e.inj_left,
    (Region.point_continuous _).isClosedEmbedding e.inj_right, hw, h, ?_⟩
  intro x y he
  obtain ⟨z, hz⟩ := (e.overlap x y he).1
  have hx : Region.point f.val z = x := Subtype.ext hz
  exact ⟨z, hx, e.inj_right ((hw z).symm.trans (hx.symm ▸ he))⟩

theorem Realized.cover (q : Realized f g) (x : q.region.region.carrier) :
    (∃ y, Region.point q.left.val y = x) ∨ (∃ y, Region.point q.right.val y = x) := by
  rcases x.property with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
  · exact Or.inl ⟨⟨y, hy⟩, Subtype.ext ((q.left_point ⟨y, hy⟩).trans ey)⟩
  · exact Or.inr ⟨⟨y, hy⟩, Subtype.ext ((q.right_point ⟨y, hy⟩).trans ey)⟩

theorem exists_pair [LocallyCompactSpace ModelSpace] (f : D ⟶ U) (g : D ⟶ V)
    (hf : Function.Injective (Region.point f.val))
    (hg : Function.Injective (Region.point g.val)) (hs : Region.Facing f.val g.val) :
    ∃ (Q : StructuredRegion action) (l : U ⟶ Q) (r : V ⟶ Q), Result f g l r ∧
      ClosedPair (Region.point f.val) (Region.point g.val)
        (Region.point l.val) (Region.point r.val) := by
  rcases D.region.carrier.eq_empty_or_nonempty with he | hne
  · have e := empty_result f g he
    exact ⟨_, _, _, e, pair_of_cover hf hg e (sumCone_cover U V)⟩
  · let q := realize f g hf hg hne hs
    exact ⟨_, _, _, q.result, pair_of_cover hf hg q.result q.cover⟩

end Wormholes.Spatial.Germ.Spacetime

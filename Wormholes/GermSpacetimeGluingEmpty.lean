module

public import Wormholes.GermSpacetimeResult
public import Wormholes.GermSpacetimeSumBoundary
public import Wormholes.GermXStructureEmpty

/-!
# Gluing along ∅

The empty 𝓧-manifold is initial, so the disjoint union is a
pushout. Both inclusions preserve the germs of spacetime along
the boundary. The description includes empty regions.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter Set CategoryTheory

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {A B D : StructuredRegion action}

private theorem image_from_empty (f : D ⟶ A) (hd : D.region.carrier = ∅) :
    Region.image f.val = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨x, rfl⟩
  exact notMem_empty x.val (hd ▸ x.property)

theorem empty_result (f : D ⟶ A) (g : D ⟶ B) (hd : D.region.carrier = ∅) :
    Result f g (sumCone A B).leftMap (sumCone A B).rightMap where
  pushout := Region.pushout_of_unique ((StructuredRegion.initial D hd _).2.elim _ _)
    (fun a b _ => (sumCone A B).universal a b)
  inj_left := by
    intro x y h
    have e := congrArg Subtype.val h
    rw [sumCone_left, sumCone_left] at e
    exact Subtype.ext (Sum.inl.inj e)
  inj_right := by
    intro x y h
    have e := congrArg Subtype.val h
    rw [sumCone_right, sumCone_right] at e
    exact Subtype.ext (Sum.inr.inj e)
  overlap := by
    intro x y h
    have e := congrArg Subtype.val h
    rw [sumCone_left, sumCone_right] at e
    cases e
  exterior_left := by
    rw [sumCone_left_val]
    apply Region.exterior_mk
    intro _ _
    apply Eventually.of_forall
    intro y
    refine ((sumConeLeftRep A B).hits_of_eq (y := Sum.inl y) rfl).trans ?_
    change Sum.inl y ∈ Sum.inl '' A.region.carrier ∪ Sum.inr '' B.region.carrier ↔ _
    simp
  exterior_right := by
    rw [sumCone_right_val]
    apply Region.exterior_mk
    intro _ _
    apply Eventually.of_forall
    intro y
    refine ((sumConeRightRep A B).hits_of_eq (y := Sum.inr y) rfl).trans ?_
    change Sum.inr y ∈ Sum.inl '' A.region.carrier ∪ Sum.inr '' B.region.carrier ↔ _
    simp
  boundary := by
    rw [image_from_empty f hd, image_from_empty g hd, sdiff_empty, sdiff_empty,
      Region.direct_eq_image _ A.region.compact.isClosed.frontier_subset Sum.inl (sumCone_left A B),
      Region.direct_eq_image _ B.region.compact.isClosed.frontier_subset Sum.inr (sumCone_right A B)]
    exact sumCone_frontier A B
  regular := sumCone_boundaryModel A B

end Wormholes.Spatial.Germ.Spacetime

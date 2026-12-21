module

public import Wormholes.GermSpacetimeSum
public import Wormholes.GermGluingBoundaryCharts

/-!
# Boundary charts on disjoint unions of regions with 𝓧-structure

The summands are open in the ambient sum. Transport a boundary chart
through the corresponding inclusion, using the given frontier point
to define an inverse on the other summand.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open Set Filter
open scoped Topology Manifold ContDiff

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  (A B : StructuredRegion action)

private theorem frontier_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (L : Set Y) :
    frontier (Sum.inl '' K ∪ Sum.inr '' L) =
      Sum.inl '' frontier K ∪ Sum.inr '' frontier L := by
  rw [← image_preimage_inl_union_image_preimage_inr (frontier _),
    isOpenMap_inl.preimage_frontier_eq_frontier_preimage continuous_inl,
    isOpenMap_inr.preimage_frontier_eq_frontier_preimage continuous_inr]
  simp [preimage_union, preimage_image_eq _ Sum.inl_injective,
    preimage_image_eq _ Sum.inr_injective]

theorem sumCone_frontier :
    frontier (sumCone A B).apex.region.carrier =
      Sum.inl '' frontier A.region.carrier ∪ Sum.inr '' frontier B.region.carrier :=
  frontier_sum _ _

private theorem transport_inclusion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ModelSpace X] [ChartedSpace ModelSpace Y] {boundaryModel : Set ModelSpace} {x : X}
      {K : Set X} {L : Set Y}
    (hx : BoundaryModelAt smoothModel boundaryModel K x) (f : X → Y) (g : Y → X)
    (ho : IsOpen (range f)) (hg : Function.LeftInverse g f)
    (hs : ContMDiff smoothModel smoothModel ∞ f) (hi : ContMDiff smoothModel smoothModel ∞ g)
    (h : ∀ y, f y ∈ L ↔ y ∈ K) : BoundaryModelAt smoothModel boundaryModel L (f x) := by
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := univ
    target := range f
    map_source' := fun y _ => mem_range_self y
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun y _ => hg y
    right_inv' := by rintro _ ⟨y, rfl⟩; exact congrArg f (hg y)
    open_source := isOpen_univ
    open_target := ho
    continuousOn_toFun := hs.continuous.continuousOn
    continuousOn_invFun := hi.continuous.continuousOn }
  exact hx.transport e (mem_univ _) hs.contMDiffOn hi.contMDiffOn (Eventually.of_forall h)

private theorem boundary_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ModelSpace X] [ChartedSpace ModelSpace Y] {boundaryModel : Set ModelSpace} {K : Set X}
      {L : Set Y}
    (ha : BoundaryModel smoothModel boundaryModel K) (hb : BoundaryModel smoothModel boundaryModel L) :
    BoundaryModel smoothModel boundaryModel (Sum.inl '' K ∪ Sum.inr '' L) := by
  intro z hz
  rw [frontier_sum] at hz
  rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact transport_inclusion (ha x hx) Sum.inl (Sum.elim id (fun _ => x))
      isOpen_range_inl (fun _ => rfl) ContMDiff.inl
      (contMDiff_id.sumElim contMDiff_const) (by simp)
  · exact transport_inclusion (hb y hy) Sum.inr (Sum.elim (fun _ => y) id)
      isOpen_range_inr (fun _ => rfl) ContMDiff.inr
      (contMDiff_const.sumElim contMDiff_id) (by simp)

theorem sumCone_boundaryModel {boundaryModel : Set ModelSpace}
    (ha : BoundaryModel smoothModel boundaryModel A.region.carrier)
      (hb : BoundaryModel smoothModel boundaryModel B.region.carrier) :
    BoundaryModel smoothModel boundaryModel (sumCone A B).apex.region.carrier :=
  boundary_sum ha hb

end Wormholes.Spatial.Germ.Spacetime

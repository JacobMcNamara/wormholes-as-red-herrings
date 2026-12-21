module

public import Wormholes.GermSpacetimeResult

/-!
# The gluing square and its remaining boundary

The maps on points are the two open embeddings restricted
to the compact regions. Away from the common boundary, the
germ of the corresponding region is unchanged. This identifies
the boundary and its smooth charts.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.Realized

open Filter Set CategoryTheory
open scoped Topology

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {A B D : StructuredRegion action} {f : D ⟶ A} {g : D ⟶ B} (q : Realized f g)

theorem left_point (x : A.region.carrier) :
    (Region.point q.left.val x).val = q.chart.chart.left x.val := by
  rw [q.left_val]
  apply Option.some.inj
  erw [← Region.point_mk]
  rfl

theorem right_point (y : B.region.carrier) :
    (Region.point q.right.val y).val = q.chart.chart.right y.val := by
  rw [q.right_val]
  apply Option.some.inj
  erw [← Region.point_mk]
  rfl

theorem exterior_left : Region.Exterior q.left.val (Region.image f.val) := by
  rw [q.left_val]
  apply Region.exterior_mk
  intro x hx
  filter_upwards [q.chart.chart.left_germ A.region.compact B.region.compact x hx] with y hy
  change (∃ z ∈ q.chart.chart.support, some (q.chart.chart.left y) = some z) ↔ _
  exact ⟨fun ⟨_,hz,h⟩ => hy.mp ((Option.some.inj h).symm ▸ hz),
    fun h => ⟨_,hy.mpr h,rfl⟩⟩

theorem exterior_right : Region.Exterior q.right.val (Region.image g.val) := by
  rw [q.right_val]
  apply Region.exterior_mk
  intro x hx
  filter_upwards [q.chart.chart.right_germ A.region.compact B.region.compact x hx] with y hy
  change (∃ z ∈ q.chart.chart.support, some (q.chart.chart.right y) = some z) ↔ _
  exact ⟨fun ⟨_,hz,h⟩ => hy.mp ((Option.some.inj h).symm ▸ hz),
    fun h => ⟨_,hy.mpr h,rfl⟩⟩

theorem result : Result f g q.left q.right where
  pushout := q.pushout
  inj_left := by
    intro x y h
    have he := congrArg Subtype.val h
    rw [q.left_point, q.left_point] at he
    exact Subtype.ext (q.chart.chart.left.injOn (q.chart.chart.first x.property)
      (q.chart.chart.first y.property) he)
  inj_right := by
    intro x y h
    have he := congrArg Subtype.val h
    rw [q.right_point, q.right_point] at he
    exact Subtype.ext (q.chart.chart.right.injOn (q.chart.chart.second x.property)
      (q.chart.chart.second y.property) he)
  overlap := by
    intro x y h
    have he := congrArg Subtype.val h
    rw [q.left_point, q.right_point] at he
    obtain ⟨hs,hy⟩ := (q.chart.chart.overlap x x.property y y.property).mp he
    exact ⟨hs,hy ▸ q.change.maps hs⟩
  exterior_left := q.exterior_left
  exterior_right := q.exterior_right
  boundary := by
    rw [Region.direct_eq_image q.left.val
        (sdiff_subset.trans A.region.compact.isClosed.frontier_subset) _ q.left_point,
      Region.direct_eq_image q.right.val
        (sdiff_subset.trans B.region.compact.isClosed.frontier_subset) _ q.right_point]
    exact q.boundary
  regular := q.regular

end Wormholes.Spatial.Germ.Spacetime.Realized

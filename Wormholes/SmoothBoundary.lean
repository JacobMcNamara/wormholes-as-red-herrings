module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Boundary and component finiteness for smooth one-manifolds

The boundary of a C¹ manifold modeled on the closed half-line is discrete.
Compactness therefore makes the boundary finite. Compact charted spaces over
the half-line also have finitely many connected components, independently of
differentiability. No Hausdorff or second-countability assumption is needed.
-/

public section

namespace Wormholes.SmoothOne

open Set
open scoped Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

section Boundary

variable [IsManifold (𝓡∂ 1) 1 M]

/-- Every boundary point in a half-line chart is sent to the endpoint. -/
theorem boundary_chart_eq_zero (e : OpenPartialHomeomorph M (EuclideanHalfSpace 1))
    (he : e ∈ atlas (EuclideanHalfSpace 1) M) {x : M}
    (hx : x ∈ e.source) (hb : (𝓡∂ 1).IsBoundaryPoint x) : e x = 0 := by
  have hnot : ¬ 0 < (e x).val 0 := by
    intro hpos
    have hi : (𝓡∂ 1).IsInteriorPoint x := by
      apply ((𝓡∂ 1).isInteriorPoint_iff_of_mem_atlas (n := 1) (by simp) he hx).mpr
      change (𝓡∂ 1) (e x) ∈ interior (e.extend (𝓡∂ 1)).target
      apply e.mem_interior_extend_target (y := e x) (e.map_source hx)
      simpa only [interior_range_modelWithCornersEuclideanHalfSpace,
        mem_ofPred_eq, modelWithCornersEuclideanHalfSpace_apply] using hpos
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb
  apply Subtype.ext
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact le_antisymm (not_lt.mp hnot) (e x).property

/-- A chart of a boundary point contains no other boundary point. -/
theorem boundary_eq_of_mem_chart_source {x y : M}
    (hx : (𝓡∂ 1).IsBoundaryPoint x) (hy : (𝓡∂ 1).IsBoundaryPoint y)
    (hxy : y ∈ (chartAt (EuclideanHalfSpace 1) x).source) : y = x := by
  apply (chartAt (EuclideanHalfSpace 1) x).injOn hxy (mem_chart_source _ _)
  rw [boundary_chart_eq_zero _ (chart_mem_atlas _ _) hxy hy,
    boundary_chart_eq_zero _ (chart_mem_atlas _ _) (mem_chart_source _ _) hx]

/-- The boundary of a C¹ one-manifold is discrete. -/
theorem boundary_discrete (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M] :
    DiscreteTopology ((𝓡∂ 1).boundary M) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have hset : (Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 1) x.val).source :
      Set ((𝓡∂ 1).boundary M)) = {x} := by
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (Subtype.ext
        (boundary_eq_of_mem_chart_source x.property y.property hy))
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact mem_chart_source _ _
  rw [← hset]
  exact (chartAt (EuclideanHalfSpace 1) x.val).open_source.preimage continuous_subtype_val

/-- A compact C¹ one-manifold has finite boundary. -/
theorem boundary_finite (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M]
    [CompactSpace M] : Finite ((𝓡∂ 1).boundary M) := by
  let := boundary_discrete M
  let : CompactSpace ((𝓡∂ 1).boundary M) :=
    isCompact_iff_compactSpace.mp ((𝓡∂ 1).isClosed_boundary (n := 1) (by simp)).isCompact
  exact finite_of_compact_of_discrete

end Boundary

/-- Compact charted spaces over the half-line have finitely many components. -/
theorem finite_connectedComponents (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [CompactSpace M] :
    Finite (ConnectedComponents M) := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) M
  infer_instance

end Wormholes.SmoothOne

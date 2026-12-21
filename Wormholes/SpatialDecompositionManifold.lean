module

public import Wormholes.SpatialDecomposition
public import Mathlib.Geometry.Manifold.Instances.Real

/-! # Finite component decompositions for compact manifolds in arbitrary dimension -/

@[expose] public noncomputable section

namespace Wormholes.Spatial

universe u v

/-- A compact space with locally connected charts has finitely many components.
The result uses only the topological atlas, so no smoothness hypothesis is needed. -/
theorem finite_connectedComponents_charted (H : Type v) [TopologicalSpace H]
    [LocallyConnectedSpace H] (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] : Finite (ConnectedComponents M) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact finite_connectedComponents M

/-- Compact manifolds with Euclidean charts, in every finite dimension. -/
theorem finite_connectedComponents_euclidean (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] :
    Finite (ConnectedComponents M) :=
  finite_connectedComponents_charted (EuclideanSpace ℝ (Fin n)) M

/-- Compact manifolds with boundary, in every positive finite dimension. -/
theorem finite_connectedComponents_halfSpace (n : ℕ) [NeZero n]
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [CompactSpace M] : Finite (ConnectedComponents M) :=
  finite_connectedComponents_charted (EuclideanHalfSpace n) M

/-- Compact manifolds with corners, in every finite dimension. -/
theorem finite_connectedComponents_quadrant (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] [CompactSpace M] :
    Finite (ConnectedComponents M) :=
  finite_connectedComponents_charted (EuclideanQuadrant n) M

end Wormholes.Spatial

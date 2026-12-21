module

public import Wormholes.SmoothBoundary
public import Mathlib

/-!
# Compact embedded interval arcs
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Manifold Topology

/-- A compact interval embedded in a space, with open image away from its
two endpoints. Its full image may have additional interior at an endpoint. -/
structure ChartArc (M : Type*) [TopologicalSpace M] where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  path : C(Set.Icc lo hi, M)
  embedding : IsEmbedding path
  open_middle : IsOpen (path '' {z | lo < z.val ∧ z.val < hi})

end Wormholes.SmoothOne

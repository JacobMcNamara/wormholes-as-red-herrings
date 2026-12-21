module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# A cover by two closed subspaces with a specified intersection

These are pointwise and topological properties of the maps. They
let us glue additional bundle data over a chosen pushout of regions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set Topology
universe u v w a b
variable {D : Type u} {A : Type v} {B : Type a} {Q : Type b}
  [TopologicalSpace D] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
  {f : D → A} {g : D → B} {i : A → Q} {j : B → Q}

structure ClosedPair (f : D → A) (g : D → B) (i : A → Q) (j : B → Q) : Prop where
  first : IsClosedEmbedding f
  second : IsClosedEmbedding g
  left : IsClosedEmbedding i
  right : IsClosedEmbedding j
  comm : ∀ z, i (f z) = j (g z)
  cover : ∀ q, (∃ x, i x = q) ∨ (∃ y, j y = q)
  meet : ∀ x y, i x = j y → ∃ z, f z = x ∧ g z = y

end Wormholes.Spatial.Germ

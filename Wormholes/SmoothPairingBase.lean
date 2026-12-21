module

public import Wormholes.SmoothComponentShapes

/-! # Classification of components as intervals or circles -/

public section

namespace Wormholes.SmoothOne

variable {M : Type*} [TopologicalSpace M]

structure Classified (B : Set M) : Prop where
  shape : ∀ x : M, Segment B (connectedComponent x) ∨ Loop B (connectedComponent x)

end Wormholes.SmoothOne

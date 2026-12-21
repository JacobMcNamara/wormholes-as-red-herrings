module

public import Wormholes.SourceGermChart

/-!
# Topology on 𝓧-preserving local diffeomorphisms

For fixed 𝓧-manifolds M and N a point of M ⟶ N is a smooth
local diffeomorphism f with an identification of the structure on M
with the pullback of that on N. Both parts can vary. For a sheaf
of spaces SourceStructurePaths obtains this topology from paths modulo
homotopy relative to their endpoints.

This is one part of the choice of topology used to make sense of
continuous gluing in the proof of Proposition B.4.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

/-- Topologize each set of 𝓧-preserving local diffeomorphisms.
Joint continuity of composition is not required here. -/
structure XLocalDiffeomorphTopology (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) where
  hom : ∀ X Y : sources.XManifold, TopologicalSpace (X ⟶ Y)

end Wormholes.Source.SmoothStack

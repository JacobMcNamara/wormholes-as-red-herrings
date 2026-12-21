module

public import Wormholes.GermRegionEtale
public import Wormholes.GermPatchGerm

/-!
# Ambient manifolds for the local source data

Use a family containing every Hausdorff second countable smooth
manifold of the chosen model in the given universe. The empty
manifold and disconnected manifolds are permitted.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

structure Spacetime (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) where
  space : Type u
  [topology : TopologicalSpace space]
  [hausdorff : T2Space space]
  [countable : SecondCountableTopology space]
  [charts : ChartedSpace ModelSpace space]
  [manifold : IsManifold smoothModel ∞ space]

attribute [instance] Spacetime.topology Spacetime.hausdorff Spacetime.countable
  Spacetime.charts Spacetime.manifold

namespace Spacetime

instance locallyCompact [LocallyCompactSpace ModelSpace] (X : Spacetime.{u} smoothModel) :
    LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace ModelSpace X.space

abbrev spaces (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : Spacetime.{u} smoothModel → Type u :=
    space

abbrev rule (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : Rule (spaces.{u} smoothModel) :=
  Rule.etale smoothModel (spaces smoothModel)

end Spacetime

end Wormholes.Spatial.Germ

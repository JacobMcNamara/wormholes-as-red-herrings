module

public import Wormholes.GermRegion
public import Wormholes.GermSmooth

/-!
# The smooth rule for ambient maps of compact regions

Every point in the germ's domain uses the given ambient charts.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Rule

open scoped Manifold ContDiff

universe v u

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]

def smooth (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (X : D → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)] : Rule X where
  adm f x := ContMDiffAt smoothModel smoothModel ∞ f x
  continuous h := h.continuousAt
  congr h e := h.congr_of_eventuallyEq e.symm
  identity _ := contMDiffAt_id
  comp h k := k.comp _ h

end Wormholes.Spatial.Germ.Rule

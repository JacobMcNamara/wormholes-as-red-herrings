module

public import Wormholes.SmoothGluing
public import Wormholes.SmoothValue
public import Wormholes.SmoothFrameBarDagger
public import Wormholes.IntervalEmbeddingSew
public import Wormholes.IntervalEmbeddingTransport

/-!
# Compact marked spaces with a finite collection of boundary names
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe u v w

/-- A compact topological one-manifold with the interval/circle classification
and a two-axis covering. The classification follows from C¹ half-space
charts by `classified`. Boundary points have distinct names and names
already used by a seam need no longer occur. -/
structure Space (α : Type w) where
  base : Type u
  [top : TopologicalSpace base]
  [hausdorff : T2Space base]
  [compact : CompactSpace base]
  [components : Finite (ConnectedComponents base)]
  boundary : Set base
  [finite : Finite boundary]
  shape : Classified boundary
  ref : Reference shape
  ends : Ends boundary
  total : Type v
  [topE : TopologicalSpace total]
  [act : MulAction FrameLifts total]
  π : total → base
  cover : IsQuotientCoveringMap π FrameLifts
  axes : FrameAxes total
  boundaryLifts : BoundaryLifts π axes ref ends
  names : boundary ↪ α

namespace Space

attribute [instance] top hausdorff compact components finite topE act

variable {α : Type*} (X : Space α)

/-- The interval and circle data, indexed by the boundary labels. Unused labels are inactive. -/
def gluingData : IntervalGluingData α := (X.boundaryLifts.diagram X.cover).gluingData.pad X.names

def amplitude : ℂ := value X.boundary X.π

theorem valid : X.gluingData.Valid := (X.boundaryLifts.diagram X.cover).valid.pad X.names

theorem active (x : α) : X.gluingData.mate x ≠ x ↔ x ∈ Set.range X.names := by
  by_cases hx : x ∈ Set.range X.names
  · obtain ⟨y,rfl⟩ := hx
    rw [gluingData,IntervalGluingData.pad_mate]
    exact iff_of_true
      (fun h => (X.boundaryLifts.diagram X.cover).full y (X.names.injective h)) ⟨_,rfl⟩
  · rw [gluingData,IntervalGluingData.pad_mate_out _ _ hx]
    simp [hx]

theorem closed : X.gluingData.closed = closedCodes X.boundary X.π :=
  X.boundaryLifts.diagram_closed X.cover

theorem amplitude_eq : X.amplitude = Circles.ζ X.gluingData.closed := by
  rw [X.closed]
  rfl

theorem full (e : X.boundary ≃ α) (he : X.names = e.toEmbedding) :
    X.gluingData = ((X.boundaryLifts.diagram X.cover).transport (SignModel.Signed.withPositiveSigns
      e)).gluingData := by
  rw [gluingData,he,IntervalGluingData.pad_equiv]
  rfl

end Space

end Wormholes.SmoothOne

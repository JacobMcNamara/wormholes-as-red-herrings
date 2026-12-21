module

public import Wormholes.SmoothEncodingCircles
public import Wormholes.SmoothFrameMap
public import Wormholes.SmoothClosedFunctor

/-!
# Isomorphisms of covers with specified lifts on the boundary
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

/-- A principal cover with its two-axis map and specified boundary lifts.
The reference directions, boundary marks and in/out flags are fixed.
Total spaces may vary. -/
structure CoverWithBoundaryLifts {h : Classified B} (u : Reference h) (m : Ends B) where
  total : Type v
  [top : TopologicalSpace total]
  [act : MulAction FrameLifts total]
  π : total → M
  cover : IsQuotientCoveringMap π FrameLifts
  axes : FrameAxes total
  boundaryLifts : BoundaryLifts π axes u m

namespace CoverWithBoundaryLifts

attribute [instance] top act

/-- Record the actual transports and retain the identity of every circle. -/
def coordinates (X : CoverWithBoundaryLifts u m) : (B → FrameLifts) × (ClosedPart B → ℤˣ) :=
  (h.qAt X.cover X.boundaryLifts.lift, ClosedPart.code X.π)

/-- Isomorphism over the identity on the base, respecting both axis
flags, the full principal action, and each chosen lift. -/
def Isomorphic (X : CoverWithBoundaryLifts.{v} u m) (Y : CoverWithBoundaryLifts.{w} u m) : Prop :=
  ∃ e : X.total ≃ₜ Y.total, (∀ z, Y.π (e z) = X.π z) ∧
    (∀ z, Y.axes.axis (e z) = X.axes.axis z) ∧ (∀ (q : FrameLifts) z, e (q • z) = q • e z) ∧
    (∀ x, e (X.boundaryLifts.lift x).val = (Y.boundaryLifts.lift x).val)

variable {X : CoverWithBoundaryLifts.{v} u m} {Y : CoverWithBoundaryLifts.{w} u m}

theorem Isomorphic.coordinates_eq (he : X.Isomorphic Y) :
    X.coordinates = Y.coordinates := by
  obtain ⟨e,hπ,_,he,hl⟩ := he
  symm
  apply Prod.ext
  · funext x
    exact frameTransport_natural X.cover Y.cover id e e.continuous he hπ
      (h.travel x) (h.travel x) rfl _ _ _ _ (hl x) (hl _)
  · funext c
    apply ClosedPart.code_congr (π := X.π) (ρ := Y.π) c c
    simpa using hasSection_image_iff (π := X.π) (π' := Y.π)
      (Homeomorph.refl M) e hπ c.points

end CoverWithBoundaryLifts

end Wormholes.SmoothOne

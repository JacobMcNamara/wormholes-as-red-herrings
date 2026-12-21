module

public import Wormholes.SmoothFrameBoundary
public import Wormholes.SmoothHolonomy
public import Wormholes.StabilizedPinMatching

/-!
# From marked frame coverings to complete signed interval diagrams
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    (hp : IsQuotientCoveringMap π FrameLifts) {B : Set M}

namespace BoundaryLifts

variable {h : Classified B} {frameAxes : FrameAxes E} {u : Reference h} {m : Ends B}
    [Finite (ClosedPart B)] (l : BoundaryLifts π frameAxes u m)

def matching : Matching m where
  mate := h.mate
  label := h.qAt hp l.lift
  circles := frameCircles B π
  twice := h.mate_mate
  active := h.mate_ne
  proj := l.qAt_project hp
  reverse := h.qAt_reverse hp l.lift

/-- The oriented transport at each paired endpoint and every circle, with multiplicity. -/
def diagram : IntervalDiagram B := (matchingEquiv m).symm (l.matching hp)

theorem represents : matchingEquiv m (l.diagram hp) = l.matching hp :=
  (matchingEquiv m).apply_symm_apply _

theorem pin_represents : pinMatchingEquiv m (l.diagram hp) = (l.matching hp).toPin :=
  congrArg Matching.toPin (l.represents hp)

theorem diagram_mate (x y : B) :
    (l.diagram hp).gluingData.mate x = y ↔ y ≠ x ∧ y.val ∈ connectedComponent x.val :=
  h.mate_iff x y

theorem diagram_label (x : B) (γ : Path x.val (h.mate x).val) :
    strand (m.pointData x) (m.pointData (h.mate x)) (m.input x) (m.input (h.mate x))
      ((l.diagram hp).gluingData.weight x) =
    frameTransport hp γ (l.lift x) (l.lift (h.mate x)) := by
  exact ((l.matching hp).realizes x).trans (h.qAt_eq hp l.lift x γ)

theorem diagram_closed : (l.diagram hp).gluingData.closed = closedCodes B π :=
  circleEquiv.symm_apply_apply _

theorem unique (f : IntervalDiagram B) (hf : f.gluingData.mate = h.mate)
    (hw : ∀ x, strand (m.pointData x) (m.pointData (h.mate x)) (m.input x) (m.input (h.mate x))
      (f.gluingData.weight x) = frameTransport hp (h.travel x) (l.lift x) (l.lift (h.mate x)))
    (hc : f.gluingData.closed = closedCodes B π) : f = l.diagram hp := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · exact hf
  · funext x
    exact strand_injective _ _ _ _ ((hw x).trans (l.diagram_label hp x (h.travel x)).symm)
  · exact hc.trans (l.diagram_closed hp).symm

theorem signs_change (k : BoundaryLifts π frameAxes u m) :
    ∃ r : B → ℤˣ, ∀ x, (k.diagram hp).gluingData.weight x =
      (l.diagram hp).gluingData.weight x * (r x * r (h.mate x)) := by
  obtain ⟨r,hr⟩ := l.change hp k
  refine ⟨r,fun x => ?_⟩
  apply strand_injective (m.pointData x) (m.pointData (h.mate x)) (m.input x) (m.input (h.mate x))
  rw [strand_twist,k.diagram_label hp x (h.travel x),l.diagram_label hp x (h.travel x),
    hr,hr,frameTransport_relabel,central_inverse,central_mul]
  rw [central_comm (r (h.mate x)),mul_assoc,central_comm (r (h.mate x))]

end BoundaryLifts

end Wormholes.SmoothOne

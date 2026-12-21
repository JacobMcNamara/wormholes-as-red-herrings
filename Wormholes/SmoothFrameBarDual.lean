module

public import Wormholes.SmoothFrameBar

/-!
# Reversing the arrow of time on a fixed frame covering

The point normal and the incoming flag are both reversed. Their sum
in the reference-frame condition is unchanged, so no lift is moved.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint
variable {α : Type*}

def Ends.dual (m : Ends α) : Ends α where
  pointData x := PinPoint.dual (m.pointData x)
  input x := !(m.input x)

theorem Ends.dirs_dual (m : Ends α) (x y : α) : m.dual.dirs x y = m.dirs x y := by
  apply Prod.ext
  · change Bool.not (((Bool.not (m.pointData x).negativeNormal) ^^ Bool.not (m.input x)) ^^
      ((Bool.not (m.pointData y).negativeNormal) ^^ Bool.not (m.input y))) =
      Bool.not (((m.pointData x).negativeNormal ^^ m.input x) ^^ ((m.pointData y).negativeNormal ^^ m.input y))
    simp
  · rfl

@[simp] theorem Ends.dual_dual (m : Ends α) : m.dual.dual = m := by
  cases m with
  | mk pointData input =>
    change Ends.mk (fun x => PinPoint.dual (PinPoint.dual (pointData x))) (fun x => !(!(input x))) =
      Ends.mk pointData input
    simp

theorem Ends.conjugate_dual (m : Ends α) : m.conjugate.dual = m.dual.conjugate := rfl

namespace Matching

variable {m : Ends α}

def dual (p : Matching m) : Matching m.dual where
  mate := p.mate
  label := p.label
  circles := p.circles
  twice := p.twice
  active := p.active
  proj x := (p.proj x).trans (m.dirs_dual x (p.mate x)).symm
  reverse := p.reverse

@[simp] theorem dual_mate (p : Matching m) (x : α) : p.dual.mate x = p.mate x := rfl
@[simp] theorem dual_label (p : Matching m) (x : α) : p.dual.label x = p.label x := rfl
@[simp] theorem dual_circles (p : Matching m) : p.dual.circles = p.circles := rfl

@[simp] theorem dual_dual (p : Matching m) : p.dual.dual.reframe m.dual_dual = p := by
  apply Matching.ext
  · funext x; simp
  · funext x; simp
  · simp

end Matching
end Wormholes.PinPair.Stable

namespace Wormholes.SmoothOne

open Set Topology
open PinPoint.Stable PinPair PinPair.Stable
open scoped Classical

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] [MulAction FrameLifts E]
    {π : E → M} {B : Set M}

namespace Reference

variable {h : Classified B} (u : Reference h) (m : Ends B)

@[simp] theorem flags_dual (x : B) : u.flags m.dual x = u.flags m x := by
  change (((!(m.pointData x).negativeNormal ^^ !(m.input x)) ^^ u.side x), (m.pointData x).negativeGauge) =
    ((((m.pointData x).negativeNormal ^^ m.input x) ^^ u.side x), (m.pointData x).negativeGauge)
  simp

end Reference

namespace BoundaryLifts

variable {h : Classified B} {frameAxes : FrameAxes E} {u : Reference h} {m : Ends B}

def dual (l : BoundaryLifts π frameAxes u m) : BoundaryLifts π frameAxes u m.dual where
  lift := l.lift
  axes x := (l.axes x).trans (u.flags_dual m x).symm

@[simp] theorem dual_lift (l : BoundaryLifts π frameAxes u m) (x : B) : l.dual.lift x = l.lift x := rfl

@[simp] theorem dual_dual (l : BoundaryLifts π frameAxes u m) : l.dual.dual.reindex rfl m.dual_dual = l := by
  apply ext
  funext x
  simp

theorem conjugate_dual (l : BoundaryLifts π frameAxes u m) :
    l.bar.dual.reindex rfl m.conjugate_dual = l.dual.bar := rfl

theorem dual_transport (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)
    (x y : B) (γ : Path x.val y.val) :
    frameTransport hp γ (l.dual.lift x) (l.dual.lift y) =
      frameTransport hp γ (l.lift x) (l.lift y) := rfl

section

variable [Finite (ClosedPart B)] (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)

theorem dual_matching : l.dual.matching hp = (l.matching hp).dual := rfl

@[simp] theorem dual_matching_mate (x : B) : (l.dual.matching hp).mate x = (l.matching hp).mate x := rfl
@[simp] theorem dual_matching_label (x : B) : (l.dual.matching hp).label x = (l.matching hp).label x := rfl
@[simp] theorem dual_matching_circles : (l.dual.matching hp).circles = (l.matching hp).circles := rfl

theorem dual_diagram : l.dual.diagram hp = (l.matching hp).dual.toDiagram := rfl

@[simp] theorem dual_diagram_mate (x : B) : (l.dual.diagram hp).gluingData.mate x = (l.diagram hp).gluingData.mate x := rfl
@[simp] theorem dual_diagram_closed : (l.dual.diagram hp).gluingData.closed = (l.diagram hp).gluingData.closed := rfl

theorem dual_diagram_sign (x : B) :
    (l.dual.diagram hp).gluingData.weight x =
      edgeDualSign (m.pointData x) (m.input x) * edgeDualSign (m.pointData (h.mate x)) (m.input (h.mate x)) *
        (l.diagram hp).gluingData.weight x := by
  apply strand_injective (PinPoint.dual (m.pointData x)) (PinPoint.dual (m.pointData (h.mate x)))
    (!(m.input x)) (!(m.input (h.mate x)))
  rw [strand_dual]
  exact (l.dual.diagram_label hp x (h.travel x)).trans (l.diagram_label hp x (h.travel x)).symm

theorem dual_dual_matching : (l.dual.dual.matching hp).reframe m.dual_dual = l.matching hp := by
  apply Matching.ext
  · funext x; simp
  · funext x; simp
  · simp

@[simp] theorem dual_dual_diagram : l.dual.dual.diagram hp = l.diagram hp := by
  have hd := congrArg (fun k : BoundaryLifts π frameAxes u m => k.diagram hp) l.dual_dual
  simpa only [reindex_diagram] using hd

end
end BoundaryLifts
end Wormholes.SmoothOne

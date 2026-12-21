module

public import Wormholes.SmoothEncoding
public import Wormholes.StabilizedConjugation

/-!
# Auxiliary-frame conjugation of a marked covering

The covering, its quaternion action, and all chosen lifts stay fixed.
Conjugation reverses only the auxiliary axis used to describe a frame.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open PinPoint.Stable PinPair PinPair.Stable
open scoped Classical

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] [MulAction FrameLifts E]
    {π : E → M} {B : Set M}

namespace FrameAxes

@[ext] theorem ext {frameAxes₁ frameAxes₂ : FrameAxes E} (h : frameAxes₁.axis = frameAxes₂.axis) : frameAxes₁ = frameAxes₂ := by
  cases frameAxes₁
  cases frameAxes₂
  cases h
  rfl

def bar (frameAxes₁ : FrameAxes E) : FrameAxes E where
  axis z := ((frameAxes₁.axis z).1, !(frameAxes₁.axis z).2)
  cont := frameAxes₁.cont.fst.prodMk ((show Continuous Bool.not from continuous_of_discreteTopology).comp
    frameAxes₁.cont.snd)
  equiv := by
    intro q z
    rw [frameAxes₁.equiv]
    apply Prod.ext
    · rfl
    · change Bool.not ((project q).2 ^^ (frameAxes₁.axis z).2) =
        ((project q).2 ^^ Bool.not (frameAxes₁.axis z).2)
      cases (project q).2 <;> cases (frameAxes₁.axis z).2 <;> rfl

@[simp] theorem bar_axis (frameAxes₁ : FrameAxes E) (z : E) :
    frameAxes₁.bar.axis z = ((frameAxes₁.axis z).1, !(frameAxes₁.axis z).2) := rfl

@[simp] theorem bar_bar (frameAxes₁ : FrameAxes E) : frameAxes₁.bar.bar = frameAxes₁ := by
  apply ext
  funext z
  simp only [bar_axis, Bool.not_not, Prod.mk.eta]

end FrameAxes

namespace Reference

variable {h : Classified B} (u : Reference h) (m : Ends B)

theorem flags_conjugate (x : B) :
    u.flags m.conjugate x = ((u.flags m x).1, !(u.flags m x).2) := rfl

end Reference

namespace BoundaryLifts

variable {h : Classified B} {frameAxes₁ frameAxes₂ : FrameAxes E} {u : Reference h} {m n : Ends B}

@[ext] theorem ext {l k : BoundaryLifts π frameAxes₁ u m} (h : l.lift = k.lift) : l = k := by
  cases l
  cases k
  cases h
  rfl

def reindex (l : BoundaryLifts π frameAxes₁ u m) (hF : frameAxes₁ = frameAxes₂) (hm : m = n) :
    BoundaryLifts π frameAxes₂ u n := hF ▸ hm ▸ l

@[simp] theorem reindex_lift (l : BoundaryLifts π frameAxes₁ u m) (hF : frameAxes₁ = frameAxes₂) (hm : m = n) (x : B) :
    (l.reindex hF hm).lift x = l.lift x := by subst frameAxes₂ n; rfl

def bar (l : BoundaryLifts π frameAxes₁ u m) : BoundaryLifts π frameAxes₁.bar u m.conjugate where
  lift := l.lift
  axes x := by
    rw [FrameAxes.bar_axis, l.axes, u.flags_conjugate]

@[simp] theorem bar_lift (l : BoundaryLifts π frameAxes₁ u m) (x : B) : l.bar.lift x = l.lift x := rfl

@[simp] theorem bar_bar (l : BoundaryLifts π frameAxes₁ u m) :
    l.bar.bar.reindex frameAxes₁.bar_bar m.conjugate_conjugate = l := by
  apply ext
  funext x
  simp

theorem bar_transport (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes₁ u m)
    (x y : B) (γ : Path x.val y.val) :
    frameTransport hp γ (l.bar.lift x) (l.bar.lift y) =
      frameTransport hp γ (l.lift x) (l.lift y) := rfl

section

variable [Finite (ClosedPart B)] (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes₁ u m)

@[simp] theorem reindex_diagram (hF : frameAxes₁ = frameAxes₂) (hm : m = n) :
    (l.reindex hF hm).diagram hp = l.diagram hp := by subst frameAxes₂ n; rfl

theorem bar_matching : l.bar.matching hp = (l.matching hp).conjugate := rfl

@[simp] theorem bar_matching_mate (x : B) : (l.bar.matching hp).mate x = (l.matching hp).mate x := rfl
@[simp] theorem bar_matching_label (x : B) : (l.bar.matching hp).label x = (l.matching hp).label x := rfl
@[simp] theorem bar_matching_circles : (l.bar.matching hp).circles = (l.matching hp).circles := rfl

theorem bar_diagram : l.bar.diagram hp = (l.matching hp).conjugate.toDiagram := rfl

@[simp] theorem bar_diagram_mate (x : B) : (l.bar.diagram hp).gluingData.mate x = (l.diagram hp).gluingData.mate x := rfl
@[simp] theorem bar_diagram_closed : (l.bar.diagram hp).gluingData.closed = (l.diagram hp).gluingData.closed := rfl

theorem bar_diagram_sign (x : B) :
    (l.bar.diagram hp).gluingData.weight x =
      -(edgeConjugationSign (m.pointData x) (m.input x) * edgeConjugationSign (m.pointData (h.mate x))
        (m.input (h.mate x)) *
        (l.diagram hp).gluingData.weight x) := by
  apply strand_injective (PinPoint.bar (m.pointData x)) (PinPoint.bar (m.pointData (h.mate x)))
    (m.input x) (m.input (h.mate x))
  rw [strand_conjugate]
  exact (l.bar.diagram_label hp x (h.travel x)).trans (l.diagram_label hp x (h.travel x)).symm

theorem bar_bar_matching :
    (l.bar.bar.matching hp).reframe m.conjugate_conjugate = l.matching hp := by
  apply Matching.ext
  · funext x; simp
  · funext x; simp
  · simp

@[simp] theorem bar_bar_diagram : l.bar.bar.diagram hp = l.diagram hp := by
  have hl := l.bar_bar
  have hd := congrArg (fun k : BoundaryLifts π frameAxes₁ u m => k.diagram hp) hl
  simpa only [reindex_diagram] using hd

end
end BoundaryLifts
end Wormholes.SmoothOne

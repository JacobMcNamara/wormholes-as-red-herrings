module

public import Wormholes.SmoothGlueCodes
public import Wormholes.SmoothGlueEndpoints
public import Wormholes.SmoothGlueParts
public import Wormholes.SmoothGlueLoop

/-!
# The diagram of an actual two-point boundary identification
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open SignModel PinPoint.Stable PinPair PinPair.Stable

variable {N E H : Type*} [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → N}
    (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    {B : Set M} {C : Set N} {h : Classified B} {k : Classified C}
    {frameAxes : FrameAxes E} {frameAxes' : FrameAxes H} {u : Reference h} {v : Reference k}
    {m : Ends B} {n : Ends C} {a b : B} {c : ℤˣ}
    {gluingData : Glue B C a b} {l : BoundaryLifts π frameAxes u m} {t : BoundaryLifts ρ frameAxes' v n}

namespace LiftGlue
variable (L : LiftGlue gluingData l t c)

variable [CompactSpace M] [T2Space N] [Finite (ConnectedComponents M)]
    [Finite (ClosedPart C)]

include L hp hq

/-- The only new circle occurs when both identified ends were on a single
interval. Its sign comes from the lift of the corresponding quotient loop. -/
theorem closed_glue :
    (t.diagram hq).gluingData.closed =
      (l.diagram hp).gluingData.closed * (l.diagram hp).gluingData.extra ⟨a,b,c⟩ := by
  rw [t.diagram_closed,l.diagram_closed,IntervalGluingData.extra]
  split
  next he =>
    change h.mate a = b at he
    have hm := (congrArg h.mate he).symm.trans (h.mate_mate a)
    exact L.one_extra hp hq (gluingData.closedExtra h he) (gluingData.closedExtra_some_points h he)
      (gluingData.closedExtra_none_points h he) hm (gluingData.loop h hm) rfl
      (gluingData.loop_section_iff hq h hm L.start)
  next hn =>
    change h.mate a ≠ b at hn
    rw [mul_one]
    exact L.no_extra hp hq (gluingData.closedSame h hn) (gluingData.closedSame_points h hn)

/-- No diagram compatibility premise is needed. The topological
identification and the behavior on the marked fibers imply all three
matching equations, including the complete multiset of closed labels. -/
theorem gluing :
    (t.diagram hq).gluingData.pad gluingData.boundaryEmbedding = (l.diagram hp).gluingData.sew ⟨a,b,c⟩ :=
  L.pad_eq_of_closed hp hq (L.closed_glue hp hq)

end LiftGlue

end Wormholes.SmoothOne

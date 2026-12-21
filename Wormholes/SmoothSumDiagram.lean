module

public import Wormholes.SmoothSumBoundaryLifts
public import Wormholes.SmoothClassifiedSumComponents
public import Wormholes.SmoothClosedFunctor

/-!
# Complete signed diagrams commute with disjoint union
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
    {m : Ends B} {n : Ends C} (l : BoundaryLifts π frameAxes u m) (t : BoundaryLifts ρ frameAxes' v n)

theorem finite_closedPart_sum [Finite (ClosedPart B)] [Finite (ClosedPart C)] :
    Finite (ClosedPart (B.disjSum C)) :=
  Finite.of_equiv _ (closedPartSumEquiv B C)

variable [Finite (ClosedPart B)] [Finite (ClosedPart C)] [Finite (ClosedPart (B.disjSum C))]

omit [MulAction FrameLifts E] [MulAction FrameLifts H] in
theorem closedCodes_sum :
    closedCodes (B.disjSum C) (Sum.map π ρ) = closedCodes B π * closedCodes C ρ := by
  apply Inventory.tally_pair (closedPartSumEquiv B C) (ClosedPart.code π)
    (ClosedPart.code ρ) (ClosedPart.code (Sum.map π ρ))
  · intro c
    apply ClosedPart.code_congr
    rw [closedPartSumEquiv_inl,hasSection_sum_inl_iff]
  · intro c
    apply ClosedPart.code_congr
    rw [closedPartSumEquiv_inr,hasSection_sum_inr_iff]

namespace BoundaryLifts

omit [Finite (ClosedPart C)] in
theorem sum_weight_left (x : B) :
    ((l.sum t).diagram (cover_sum hp hq)).gluingData.weight (boundarySumEquiv B C (.inl x)) =
      (l.diagram hp).gluingData.weight x :=
  l.diagram_weight hp (cover_sum hp hq) (l.sum t) (fun y => boundarySumEquiv B C (.inl y))
    x (h.sum_mate k (.inl x)) (l.sum_qAt_left hp hq t x)
    (fun y => sumEnds_pointData (.inl y)) (fun y => sumEnds_input (.inl y))

omit [Finite (ClosedPart B)] in
theorem sum_weight_right (x : C) :
    ((l.sum t).diagram (cover_sum hp hq)).gluingData.weight (boundarySumEquiv B C (.inr x)) =
      (t.diagram hq).gluingData.weight x :=
  t.diagram_weight hq (cover_sum hp hq) (l.sum t) (fun y => boundarySumEquiv B C (.inr y))
    x (h.sum_mate k (.inr x)) (l.sum_qAt_right hp hq t x)
    (fun y => sumEnds_pointData (.inr y)) (fun y => sumEnds_input (.inr y))

theorem sum_diagram :
    (l.sum t).diagram (cover_sum hp hq) =
      ((l.diagram hp).sum (t.diagram hq)).transport (Signed.withPositiveSigns (boundarySumEquiv B C)) := by
  apply withPositiveSigns_ext
  · exact h.sum_mate k
  · rintro (x|x)
    · exact l.sum_weight_left hp hq t x
    · exact l.sum_weight_right hp hq t x
  · rw [diagram_closed,IntervalDiagram.sum_gluingData,IntervalGluingData.sum_closed,diagram_closed,diagram_closed]
    exact closedCodes_sum

end BoundaryLifts

end Wormholes.SmoothOne

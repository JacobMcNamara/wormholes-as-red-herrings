module

public import Wormholes.SmoothClassifiedSum
public import Wormholes.SmoothCoverSum
public import Wormholes.SmoothEndpointMap

/-!
# Boundary lifts for a disjoint union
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

def sumEnds (m : Ends B) (n : Ends C) : Ends (B.disjSum C) where
  pointData := Sum.elim m.pointData n.pointData ∘ (boundarySumEquiv B C).symm
  input := Sum.elim m.input n.input ∘ (boundarySumEquiv B C).symm

omit [TopologicalSpace M] [TopologicalSpace N] in
@[simp] theorem sumEnds_pointData (x : B ⊕ C) :
    (sumEnds m n).pointData (boundarySumEquiv B C x) = Sum.elim m.pointData n.pointData x := by
  simp [sumEnds]

omit [TopologicalSpace M] [TopologicalSpace N] in
@[simp] theorem sumEnds_input (x : B ⊕ C) :
    (sumEnds m n).input (boundarySumEquiv B C x) = Sum.elim m.input n.input x := by
  simp [sumEnds]

namespace Reference

def sum (u : Reference h) (v : Reference k) : Reference (h.sum k) where
  side := Sum.elim u.side v.side ∘ (boundarySumEquiv B C).symm
  opposite x := by
    obtain ⟨y,rfl⟩ := (boundarySumEquiv B C).surjective x
    simp only [Function.comp_apply]
    rw [h.sum_mate k y,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    cases y with
    | inl x => exact u.opposite x
    | inr x => exact v.opposite x

@[simp] theorem sum_side (x : B ⊕ C) :
    (u.sum v).side (boundarySumEquiv B C x) = Sum.elim u.side v.side x := by
  simp [sum]

theorem sum_flags (x : B ⊕ C) :
    (u.sum v).flags (sumEnds m n) (boundarySumEquiv B C x) =
      Sum.elim (u.flags m) (v.flags n) x := by
  rw [flags,sumEnds_pointData,sumEnds_input,sum_side]
  cases x <;> rfl

end Reference

namespace BoundaryLifts

def sumVal (y : B.disjSum C) : E ⊕ H :=
  Sum.elim (fun x => Sum.inl (l.lift x).val) (fun x => Sum.inr (t.lift x).val)
    ((boundarySumEquiv B C).symm y)

@[simp] theorem sumVal_left (x : B) :
    l.sumVal t (boundarySumEquiv B C (.inl x)) = Sum.inl (l.lift x).val := by
  simp [sumVal]

@[simp] theorem sumVal_right (x : C) :
    l.sumVal t (boundarySumEquiv B C (.inr x)) = Sum.inr (t.lift x).val := by
  simp [sumVal]

theorem sumVal_spec (y : B.disjSum C) : Sum.map π ρ (l.sumVal t y) = y.val := by
  obtain ⟨x,rfl⟩ := (boundarySumEquiv B C).surjective y
  cases x with
  | inl x => rw [sumVal_left,Sum.map_inl]; exact congrArg Sum.inl (l.lift x).property
  | inr x => rw [sumVal_right,Sum.map_inr]; exact congrArg Sum.inr (t.lift x).property

def sum : BoundaryLifts (Sum.map π ρ) (frameAxes.sum frameAxes') (u.sum v) (sumEnds m n) where
  lift y := ⟨l.sumVal t y,l.sumVal_spec t y⟩
  axes y := by
    obtain ⟨x,rfl⟩ := (boundarySumEquiv B C).surjective y
    rw [Reference.sum_flags]
    cases x with
    | inl x => simp [l.axes]
    | inr x => simp [t.axes]

theorem sum_qAt_left (x : B) :
    (h.sum k).qAt (cover_sum hp hq) (l.sum t).lift (boundarySumEquiv B C (.inl x)) =
      h.qAt hp l.lift x := by
  apply l.map_qAt_withPositiveSigns hp (cover_sum hp hq) (l.sum t) Sum.inl Sum.inl
    continuous_inl continuous_inl (fun _ _ => rfl) (fun _ => rfl)
    (fun y => boundarySumEquiv B C (.inl y)) (fun _ => rfl) x (h.sum_mate k (.inl x))
  exact l.sumVal_left t

theorem sum_qAt_right (x : C) :
    (h.sum k).qAt (cover_sum hp hq) (l.sum t).lift (boundarySumEquiv B C (.inr x)) =
      k.qAt hq t.lift x := by
  apply t.map_qAt_withPositiveSigns hq (cover_sum hp hq) (l.sum t) Sum.inr Sum.inr
    continuous_inr continuous_inr (fun _ _ => rfl) (fun _ => rfl)
    (fun y => boundarySumEquiv B C (.inr y)) (fun _ => rfl) x (h.sum_mate k (.inr x))
  exact l.sumVal_right t

end BoundaryLifts

end Wormholes.SmoothOne

module

public import Wormholes.IntervalPoint

/-! # Endpoints in the left cylinder contraction at a single point -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.OnePointContraction

open SignModel IntervalDiagram TracePairingData
open scoped Classical

abbrev Space := (PointIndex ⊕ Triple) ⊕ (Triple ⊕ PointIndex)
def input : Space := .inl (.inl 0)
def output : Space := .inr (.inr 0)
def lA : Space := .inl (.inr firstPoint)
def lB : Space := .inl (.inr secondPoint)
def lC : Space := .inl (.inr thirdPoint)
def rA : Space := .inr (.inl firstPoint)
def rB : Space := .inr (.inl secondPoint)
def rC : Space := .inr (.inl thirdPoint)

@[simp] theorem mate_input : gluingData.mate input = lA := rfl
@[simp] theorem mate_lA : gluingData.mate lA = input := rfl
@[simp] theorem mate_lB : gluingData.mate lB = lC := rfl
@[simp] theorem mate_lC : gluingData.mate lC = lB := rfl
@[simp] theorem mate_rA : gluingData.mate rA = rB := rfl
@[simp] theorem mate_rB : gluingData.mate rB = rA := rfl
@[simp] theorem mate_rC : gluingData.mate rC = output := rfl
@[simp] theorem mate_output : gluingData.mate output = rC := rfl

@[simp] theorem weight_input : gluingData.weight input = 1 := rfl
@[simp] theorem weight_lA : gluingData.weight lA = -1 := rfl
@[simp] theorem weight_lB : gluingData.weight lB = 1 := rfl
@[simp] theorem weight_lC : gluingData.weight lC = -1 := rfl

@[simp] theorem weight_rA : gluingData.weight rA = -1 := by
  change left.dag.gluingData.weight (.inl firstPoint) = -1
  rw [IntervalModel.dag_weight]
  rfl

@[simp] theorem weight_rB : gluingData.weight rB = 1 := by
  change left.dag.gluingData.weight (.inl secondPoint) = 1
  rw [IntervalModel.dag_weight]
  rfl

@[simp] theorem weight_rC : gluingData.weight rC = 1 := by
  change left.dag.gluingData.weight (.inl thirdPoint) = 1
  rw [IntervalModel.dag_weight]
  rfl

@[simp] theorem weight_output : gluingData.weight output = -1 := by
  change left.dag.gluingData.weight (.inr 0) = -1
  rw [IntervalModel.dag_weight]
  rfl

@[simp] theorem gluingData_closed : gluingData.closed = 1 := by
  change ((1 : Circles) * 1) * (1 * 1) = 1
  simp

/-- The initial mate function as an explicit eight-case table. -/
def initialMate : Space → Space
  | .inl (.inl x) => .inl (.inr (.inl (.inl x)))
  | .inl (.inr (.inl (.inl x))) => .inl (.inl x)
  | .inl (.inr (.inl (.inr x))) => .inl (.inr (.inr x))
  | .inl (.inr (.inr x)) => .inl (.inr (.inl (.inr x)))
  | .inr (.inl (.inl (.inl x))) => .inr (.inl (.inl (.inr x)))
  | .inr (.inl (.inl (.inr x))) => .inr (.inl (.inl (.inl x)))
  | .inr (.inl (.inr x)) => .inr (.inr x)
  | .inr (.inr x) => .inr (.inl (.inr x))

/-- The directional weights of the four initial intervals. -/
def initialWeight : Space → ℤˣ
  | .inl (.inl _) => 1
  | .inl (.inr (.inl (.inl _))) => -1
  | .inl (.inr (.inl (.inr _))) => 1
  | .inl (.inr (.inr _)) => -1
  | .inr (.inl (.inl (.inl _))) => -1
  | .inr (.inl (.inl (.inr _))) => 1
  | .inr (.inl (.inr _)) => 1
  | .inr (.inr _) => -1

@[simp] theorem gluingData_mate_value (x : Space) : gluingData.mate x = initialMate x := by
  rcases x with (x | ((x | x) | x)) | (((x | x) | x) | x) <;> rfl

@[simp] theorem gluingData_weight_value (x : Space) : gluingData.weight x = initialWeight x := by
  rcases x with (x | ((x | x) | x)) | (((x | x) | x) | x)
  · rfl
  · rfl
  · rfl
  · rfl
  all_goals
    change left.dag.gluingData.weight _ = _
    rw [IntervalModel.dag_weight]
    rfl

end Wormholes.PinPair.IntervalModel.OnePointContraction

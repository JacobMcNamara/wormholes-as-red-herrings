module

public import Wormholes.SmoothSpaceDagger

/-!
# Conjugation and duality with the boundary parametrization fixed
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Space

open Set Topology
open PinPoint.Stable PinPair PinPair.Stable
open scoped Classical

universe u v w
variable {α : Type w} (X : Space.{u,v,w} α)

def bar : Space.{u,v,w} α :=
  { X with
    axes := X.axes.bar
    ends := X.ends.conjugate
    boundaryLifts := X.boundaryLifts.bar }

def dual : Space.{u,v,w} α :=
  { X with
    ends := X.ends.dual
    boundaryLifts := X.boundaryLifts.dual }

@[simp] theorem bar_names : X.bar.names = X.names := rfl
@[simp] theorem dual_names : X.dual.names = X.names := rfl

@[simp] theorem bar_pointData (x : X.boundary) : X.bar.ends.pointData x = PinPoint.bar (X.ends.pointData x) := rfl
@[simp] theorem dual_pointData (x : X.boundary) : X.dual.ends.pointData x = PinPoint.dual (X.ends.pointData x) := rfl
@[simp] theorem bar_input (x : X.boundary) : X.bar.ends.input x = X.ends.input x := rfl
@[simp] theorem dual_input (x : X.boundary) : X.dual.ends.input x = !(X.ends.input x) := rfl

@[simp] theorem bar_lift (x : X.boundary) : X.bar.boundaryLifts.lift x = X.boundaryLifts.lift x := rfl
@[simp] theorem dual_lift (x : X.boundary) : X.dual.boundaryLifts.lift x = X.boundaryLifts.lift x := rfl

theorem bar_matching : X.bar.boundaryLifts.matching X.bar.cover =
    (X.boundaryLifts.matching X.cover).conjugate := rfl
theorem dual_matching : X.dual.boundaryLifts.matching X.dual.cover = (X.boundaryLifts.matching X.cover).dual :=
    rfl

@[simp] theorem bar_gluingData_mate (x : α) : X.bar.gluingData.mate x = X.gluingData.mate x := rfl
@[simp] theorem dual_gluingData_mate (x : α) : X.dual.gluingData.mate x = X.gluingData.mate x := rfl
@[simp] theorem bar_gluingData_closed : X.bar.gluingData.closed = X.gluingData.closed := rfl
@[simp] theorem dual_gluingData_closed : X.dual.gluingData.closed = X.gluingData.closed := rfl

theorem bar_gluingData_weight (x : X.boundary) :
    X.bar.gluingData.weight (X.names x) =
      -(edgeConjugationSign (X.ends.pointData x) (X.ends.input x) *
        edgeConjugationSign (X.ends.pointData (X.shape.mate x)) (X.ends.input (X.shape.mate x)) *
        X.gluingData.weight (X.names x)) := by
  change ((X.boundaryLifts.bar.diagram X.cover).gluingData.pad X.names).weight (X.names x) =
    -(edgeConjugationSign (X.ends.pointData x) (X.ends.input x) *
      edgeConjugationSign (X.ends.pointData (X.shape.mate x)) (X.ends.input (X.shape.mate x)) *
      ((X.boundaryLifts.diagram X.cover).gluingData.pad X.names).weight (X.names x))
  rw [IntervalGluingData.pad_weight, IntervalGluingData.pad_weight]
  exact X.boundaryLifts.bar_diagram_sign X.cover x

theorem dual_gluingData_weight (x : X.boundary) :
    X.dual.gluingData.weight (X.names x) =
      edgeDualSign (X.ends.pointData x) (X.ends.input x) *
        edgeDualSign (X.ends.pointData (X.shape.mate x)) (X.ends.input (X.shape.mate x)) *
        X.gluingData.weight (X.names x) := by
  change ((X.boundaryLifts.dual.diagram X.cover).gluingData.pad X.names).weight (X.names x) =
    edgeDualSign (X.ends.pointData x) (X.ends.input x) *
      edgeDualSign (X.ends.pointData (X.shape.mate x)) (X.ends.input (X.shape.mate x)) *
      ((X.boundaryLifts.diagram X.cover).gluingData.pad X.names).weight (X.names x)
  rw [IntervalGluingData.pad_weight, IntervalGluingData.pad_weight]
  exact X.boundaryLifts.dual_diagram_sign X.cover x

theorem bar_gluingData_weight_out (x : α) (hx : x ∉ Set.range X.names) : X.bar.gluingData.weight x = 1 :=
  IntervalGluingData.pad_weight_out _ X.names hx

theorem dual_gluingData_weight_out (x : α) (hx : x ∉ Set.range X.names) : X.dual.gluingData.weight x = 1 :=
  IntervalGluingData.pad_weight_out _ X.names hx

@[simp] theorem bar_amplitude : X.bar.amplitude = X.amplitude := rfl
@[simp] theorem dual_amplitude : X.dual.amplitude = X.amplitude := rfl

@[simp] theorem bar_bar_gluingData : X.bar.bar.gluingData = X.gluingData := by
  change (X.boundaryLifts.bar.bar.diagram X.cover).gluingData.pad X.names =
    (X.boundaryLifts.diagram X.cover).gluingData.pad X.names
  rw [BoundaryLifts.bar_bar_diagram]

@[simp] theorem dual_dual_gluingData : X.dual.dual.gluingData = X.gluingData := by
  change (X.boundaryLifts.dual.dual.diagram X.cover).gluingData.pad X.names =
    (X.boundaryLifts.diagram X.cover).gluingData.pad X.names
  rw [BoundaryLifts.dual_dual_diagram]

theorem bar_dual_gluingData : X.bar.dual.gluingData = X.dual.bar.gluingData := rfl

end Wormholes.SmoothOne.Space

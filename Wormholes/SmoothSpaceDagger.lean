module

public import Wormholes.SmoothSpace

/-!
# Adjoints with fixed boundary identifications

The base, covering, and boundary names stay fixed. The input flags and
auxiliary-frame description change, and the endpoint lifts acquire the
inverse of the Hermitian structure ρ. The resulting interval diagram
is the reflected diagram.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Space

open Set Topology
open PinPoint.Stable PinPair PinPair.Stable
open scoped Classical

universe u v w
variable {α : Type w} (X : Space.{u,v,w} α)

def dagger : Space.{u,v,w} α :=
  { X with
    axes := X.axes.bar
    ends := X.ends.dagger
    boundaryLifts := X.boundaryLifts.dagger X.cover }

@[simp] theorem dagger_names : X.dagger.names = X.names := rfl
@[simp] theorem dagger_pointData (x : X.boundary) : X.dagger.ends.pointData x = X.ends.pointData x := rfl
@[simp] theorem dagger_input (x : X.boundary) : X.dagger.ends.input x = !(X.ends.input x) := rfl

theorem dagger_lift (x : X.boundary) :
    X.dagger.boundaryLifts.lift x =
      frameRelabel X.cover (realize (PinPoint.rho (X.ends.pointData x)))⁻¹ (X.boundaryLifts.lift x) := rfl

theorem dagger_gluingData : X.dagger.gluingData = X.gluingData.reflect := by
  change ((X.boundaryLifts.dagger X.cover).diagram X.cover).gluingData.pad X.names =
    ((X.boundaryLifts.diagram X.cover).gluingData.pad X.names).reflect
  rw [BoundaryLifts.dagger_diagram, IntervalDiagram.reflect_gluingData, IntervalGluingData.reflect_pad]

@[simp] theorem dagger_gluingData_mate (x : α) : X.dagger.gluingData.mate x = X.gluingData.mate x := by
  rw [dagger_gluingData, IntervalGluingData.reflect_mate]

theorem dagger_gluingData_weight (x : α) :
    X.dagger.gluingData.weight x = if X.gluingData.mate x = x then 1 else -X.gluingData.weight x := by
  rw [dagger_gluingData, IntervalGluingData.reflect_weight]

theorem dagger_gluingData_weight_active (x : α) (hx : x ∈ Set.range X.names) :
    X.dagger.gluingData.weight x = -X.gluingData.weight x := by
  rw [dagger_gluingData, IntervalGluingData.reflect_weight_active _ _ ((X.active x).mpr hx)]

@[simp] theorem dagger_gluingData_closed : X.dagger.gluingData.closed = X.gluingData.closed := by
  rw [dagger_gluingData, IntervalGluingData.reflect_closed]

@[simp] theorem dagger_amplitude : X.dagger.amplitude = X.amplitude := rfl

theorem dagger_dagger_lift (x : X.boundary) :
    X.dagger.dagger.boundaryLifts.lift x = frameRelabel X.cover deck (X.boundaryLifts.lift x) :=
  X.boundaryLifts.dagger_dagger_lift X.cover x

@[simp] theorem dagger_dagger_gluingData : X.dagger.dagger.gluingData = X.gluingData := by
  rw [dagger_gluingData, dagger_gluingData, IntervalGluingData.reflect_reflect _ X.valid]

end Wormholes.SmoothOne.Space

module

public import Wormholes.SmoothFrameBarDual
public import Wormholes.StabilizedDagger

/-!
# The adjoint and the lifts of boundary points

Dagger reverses the auxiliary-axis description and applies the inverse
of the Hermitian structure ρ at every endpoint. Two daggers act by the same central
deck transformation on all lifts. Thus the matching is unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
variable {α : Type*}

def Ends.dagger (m : Ends α) : Ends α where
  pointData := m.pointData
  input x := !(m.input x)

@[simp] theorem Ends.dagger_dagger (m : Ends α) : m.dagger.dagger = m := by
  cases m with
  | mk pointData input =>
    change Ends.mk pointData (fun x => !(!(input x))) = Ends.mk pointData input
    simp

namespace Matching

variable {m n : Ends α}

@[simp] theorem reframe_toDiagram (p : Matching m) (h : m = n) :
    (p.reframe h).toDiagram = p.toDiagram := by subst n; rfl

def dagger (p : Matching m) : Matching m.dagger :=
  ofDiagram m.dagger p.toDiagram.reflect

@[simp] theorem dagger_toDiagram (p : Matching m) : p.dagger.toDiagram = p.toDiagram.reflect :=
  (matchingEquiv m.dagger).symm_apply_apply p.toDiagram.reflect

@[simp] theorem dagger_mate (p : Matching m) (x : α) : p.dagger.mate x = p.mate x := rfl

@[simp] theorem dagger_circles (p : Matching m) : p.dagger.circles = p.circles :=
  circleEquiv.apply_symm_apply _

theorem dagger_label (p : Matching m) (x : α) :
    p.dagger.label x = (realize (rho (m.pointData (p.mate x))))⁻¹ * p.label x * realize (rho (m.pointData
      x)) := by
  change strand (m.pointData x) (m.pointData (p.mate x)) (!(m.input x)) (!(m.input (p.mate x)))
    (p.toDiagram.gluingData.reflect.weight x) = _
  rw [IntervalGluingData.reflect_weight_active _ _ (p.active x), strand_dagger]
  exact congrArg (fun q => (realize (rho (m.pointData (p.mate x))))⁻¹ * q * realize (rho (m.pointData x)))
    (p.realizes x)

@[simp] theorem dagger_dagger (p : Matching m) : p.dagger.dagger.reframe m.dagger_dagger = p := by
  apply (matchingEquiv m).symm.injective
  change (p.dagger.dagger.reframe m.dagger_dagger).toDiagram = p.toDiagram
  rw [reframe_toDiagram, dagger_toDiagram, dagger_toDiagram, IntervalDiagram.reflect_reflect]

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

theorem flags_dagger (x : B) :
    u.flags m.dagger x = (!(u.flags m x).1, (u.flags m x).2) := by
  change (((m.pointData x).negativeNormal ^^ Bool.not (m.input x)) ^^ u.side x, (m.pointData x).negativeGauge) =
    (Bool.not (((m.pointData x).negativeNormal ^^ m.input x) ^^ u.side x), (m.pointData x).negativeGauge)
  simp

end Reference

namespace BoundaryLifts

variable {h : Classified B} {frameAxes : FrameAxes E} {u : Reference h} {m : Ends B}
    (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)

def dagger : BoundaryLifts π frameAxes.bar u m.dagger where
  lift x := frameRelabel hp (realize (PinPoint.rho (m.pointData x)))⁻¹ (l.lift x)
  axes x := by
    rw [FrameAxes.bar_axis, frameRelabel_val, frameAxes.equiv, project_inv, project_rho,
      l.axes, u.flags_dagger]
    simp

@[simp] theorem dagger_lift (x : B) :
    (l.dagger hp).lift x = frameRelabel hp (realize (PinPoint.rho (m.pointData x)))⁻¹ (l.lift x) := rfl

theorem dagger_transport (x y : B) (γ : Path x.val y.val) :
    frameTransport hp γ ((l.dagger hp).lift x) ((l.dagger hp).lift y) =
      (realize (PinPoint.rho (m.pointData y)))⁻¹ * frameTransport hp γ (l.lift x) (l.lift y) *
        realize (PinPoint.rho (m.pointData x)) := by
  rw [dagger_lift, dagger_lift, frameTransport_relabel, inv_inv]

theorem dagger_dagger_lift (x : B) :
    ((l.dagger hp).dagger hp).lift x = frameRelabel hp deck (l.lift x) := by
  change frameRelabel hp (realize (PinPoint.rho (m.pointData x)))⁻¹
    (frameRelabel hp (realize (PinPoint.rho (m.pointData x)))⁻¹ (l.lift x)) = _
  rw [← frameRelabel_mul, ← mul_inv_rev,
    square_of_reversal _ (by rw [project_rho]; decide)]
  exact congrArg (fun q => frameRelabel hp q (l.lift x))
    (eq_inv_of_mul_eq_one_left deck_sq).symm

section

variable [Finite (ClosedPart B)]

@[simp] theorem dagger_matching_mate (x : B) :
    ((l.dagger hp).matching hp).mate x = (l.matching hp).mate x := rfl

theorem dagger_matching_label (x : B) :
    ((l.dagger hp).matching hp).label x =
      (realize (PinPoint.rho (m.pointData (h.mate x))))⁻¹ * (l.matching hp).label x *
        realize (PinPoint.rho (m.pointData x)) :=
  l.dagger_transport hp x (h.mate x) (h.travel x)

@[simp] theorem dagger_matching_circles :
    ((l.dagger hp).matching hp).circles = (l.matching hp).circles := rfl

theorem dagger_diagram_sign (x : B) : ((l.dagger hp).diagram hp).gluingData.weight x =
    -(l.diagram hp).gluingData.weight x := by
  apply strand_injective (m.pointData x) (m.pointData (h.mate x)) (!(m.input x)) (!(m.input (h.mate x)))
  rw [strand_dagger]
  change strand (m.dagger.pointData x) (m.dagger.pointData (h.mate x)) (m.dagger.input x)
    (m.dagger.input (h.mate x)) (((l.dagger hp).diagram hp).gluingData.weight x) = _
  rw [(l.dagger hp).diagram_label hp x (h.travel x), l.dagger_transport hp]
  rw [l.diagram_label hp x (h.travel x)]

theorem dagger_diagram : (l.dagger hp).diagram hp = (l.diagram hp).reflect := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · rfl
  · funext x
    rw [IntervalDiagram.reflect_gluingData, IntervalGluingData.reflect_weight_active _ _ ((l.diagram hp).full x)]
    exact l.dagger_diagram_sign hp x
  · rfl

theorem dagger_matching : (l.dagger hp).matching hp = (l.matching hp).dagger := by
  rw [← (l.dagger hp).represents hp, l.dagger_diagram hp]
  rfl

@[simp] theorem dagger_dagger_diagram : (l.dagger hp |>.dagger hp).diagram hp = l.diagram hp := by
  rw [dagger_diagram, dagger_diagram, IntervalDiagram.reflect_reflect]

theorem dagger_dagger_matching :
    ((l.dagger hp |>.dagger hp).matching hp).reframe m.dagger_dagger = l.matching hp := by
  rw [dagger_matching, dagger_matching, Matching.dagger_dagger]

end
end BoundaryLifts
end Wormholes.SmoothOne

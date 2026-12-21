module

public import Wormholes.StabilizedClifford

/-!
# The pin group and the two marked reflections

The twisted adjoint of the quaternion lifts realizes exactly the
diagonal coordinate reversals recorded by `project`.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPoint.Stable

open CliffordAlgebra

theorem vector_pin (v : ℝ × ℝ) (hv : plane v = -1) : ι plane v ∈ pinGroup plane := by
  have h : ι plane v * ι plane v = -1 := by rw [ι_sq_scalar, hv, map_neg, map_one]
  let a : (CliffordAlgebra plane)ˣ :=
    ⟨ι plane v, -ι plane v, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩
  refine (pinGroup.units_mem_iff (x := a)).mpr ⟨Subgroup.subset_closure ⟨v, rfl⟩, ?_⟩
  change star (ι plane v) * ι plane v = 1 ∧ ι plane v * star (ι plane v) = 1
  rw [star_ι, neg_mul, mul_neg, h, neg_neg]
  exact ⟨rfl, rfl⟩

theorem clifford_mem_pin (q : FrameLifts) : clifford q ∈ pinGroup plane := by
  induction q using axes_induction with
  | one => rw [map_one]; exact (pinGroup plane).one_mem
  | hi => rw [clifford_tangentLift]; exact vector_pin (1, 0) (by simp [plane_apply])
  | hj => rw [clifford_auxiliaryLift]; exact vector_pin (0, 1) (by simp [plane_apply])
  | mul q r hq hr => rw [map_mul]; exact (pinGroup plane).mul_mem hq hr

/-- The diagonal subgroup lifted into the real negative pin group. -/
def pin : FrameLifts →* pinGroup plane := clifford.codRestrict (pinGroup plane) clifford_mem_pin

@[simp] theorem pin_val (q : FrameLifts) : (pin q : CliffordAlgebra plane) = clifford q := rfl

theorem pin_injective : Function.Injective pin :=
  fun _ _ h => clifford_injective (congrArg Subtype.val h)

def pinUnits : FrameLifts →* (CliffordAlgebra plane)ˣ := pinGroup.toUnits.comp pin

@[simp] theorem pinUnits_val (q : FrameLifts) : (pinUnits q : CliffordAlgebra plane) = clifford q := rfl

theorem pinUnits_injective : Function.Injective pinUnits :=
  pinGroup.toUnits_injective.comp pin_injective

theorem pin_range :
    pin.range = Subgroup.closure ({pin tangentLift, pin auxiliaryLift} : Set (pinGroup plane)) := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    induction q using axes_induction with
    | one => rw [map_one]; exact one_mem _
    | hi => exact Subgroup.subset_closure (by simp)
    | hj => exact Subgroup.subset_closure (by simp)
    | mul q r hq hr => rw [map_mul]; exact mul_mem hq hr
  · rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨tangentLift, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨auxiliaryLift, rfl⟩

/-- Act by the given reversals of the tangent and auxiliary axes. -/
def diagonal (b : Bool × Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  (if b.1 then -v.1 else v.1, if b.2 then -v.2 else v.2)

theorem diagonal_mul (q r : FrameLifts) (v : ℝ × ℝ) :
    diagonal (project (q * r)) v = diagonal (project q) (diagonal (project r) v) := by
  rw [project_mul]
  rcases project q with ⟨a, b⟩
  rcases project r with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [diagonal]

theorem ι_plane (v : ℝ × ℝ) : ι plane v = v.1 • tangent + v.2 • auxiliary := by
  rw [tangent, auxiliary, ← map_smul, ← map_smul, ← map_add]
  simp

theorem clifford_intertwines (q : FrameLifts) (v : ℝ × ℝ) :
    involute (clifford q) * ι plane v = ι plane (diagonal (project q) v) * clifford q := by
  induction q using axes_induction generalizing v with
  | one => simp [diagonal]
  | hi =>
    have ht : involute tangent = -tangent := involute_ι _
    rw [clifford_tangentLift, ht, project_tangentLift, ι_plane v, ι_plane (diagonal _ _)]
    simp [diagonal, mul_add, add_mul, axes_anticommute]
  | hj =>
    have ha : involute auxiliary = -auxiliary := involute_ι _
    rw [clifford_auxiliaryLift, ha, project_auxiliaryLift, ι_plane v, ι_plane (diagonal _ _)]
    simp [diagonal, mul_add, add_mul, axes_anticommute]
  | mul q r hq hr =>
    rw [map_mul, map_mul, diagonal_mul, mul_assoc, hr, ← mul_assoc, hq, mul_assoc]

/-- The twisted adjoint in Mathlib's pin group recovers the action on the axes. -/
theorem twisted_adjoint (q : FrameLifts) (v : ℝ × ℝ) :
    involute (↑(pinUnits q) : CliffordAlgebra plane) * ι plane v * ↑(pinUnits q)⁻¹ =
      ι plane (diagonal (project q) v) := by
  rw [pinUnits_val, clifford_intertwines, mul_assoc, ← pinUnits_val, Units.mul_inv, mul_one]

theorem twisted_adjoint_realize {A B : Point} (f : Iso A B) (v : ℝ × ℝ) :
    involute (↑(pinUnits (realize f)) : CliffordAlgebra plane) * ι plane v *
      ↑(pinUnits (realize f))⁻¹ = ι plane (diagonal (A.negativeNormal ^^ B.negativeNormal,
        A.negativeGauge ^^ B.negativeGauge) v) := by
  rw [twisted_adjoint, project_realize]

theorem clifford_rho (A : Point) :
    clifford (realize (rho A)) =
      (if A.negativeGauge ^^ A.negativeNormal then -1 else 1) * (auxiliary * tangent) := by
  rw [realize_rho, map_mul, map_mul, clifford_auxiliaryLift, clifford_tangentLift]
  split <;> simp

theorem clifford_reflection_square {A : Point} (f : Iso A (bar A)) :
    clifford (realize (barIso f)) * clifford (realize f) = -1 := by
  rw [← map_mul, reflection_square, clifford_deck]

end Wormholes.PinPoint.Stable

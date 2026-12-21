module

public import Wormholes.PinPlusHyperplane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-!
# A full plane rotation as two hyperplane reflections

The first normal is fixed. The second moves through half the desired
angle in the ordered orthonormal plane. The resulting map rotates the
plane through the full angle and fixes its orthogonal complement.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

def halfAxis (t : ℝ) : V :=
  Real.cos (t / 2) • v + Real.sin (t / 2) • w

include hv hvw in
theorem halfAxis_inner_v (t : ℝ) : inner ℝ (halfAxis v w t) v = Real.cos (t / 2) := by
  rw [halfAxis, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm v w, hvw, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one, mul_zero, add_zero]

include hw hvw in
theorem halfAxis_inner_w (t : ℝ) : inner ℝ (halfAxis v w t) w = Real.sin (t / 2) := by
  rw [halfAxis, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hvw, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, mul_zero, zero_add]

include hv hw hvw in
theorem halfAxis_unit (t : ℝ) : ‖halfAxis v w t‖ = 1 := by
  have h : ‖halfAxis v w t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold halfAxis
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      halfAxis_inner_v v w hv hvw, halfAxis_inner_w v w hw hvw, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)

theorem continuous_halfAxis : Continuous (halfAxis v w) := by
  unfold halfAxis
  fun_prop

theorem halfAxis_zero : halfAxis v w 0 = v := by simp [halfAxis]

theorem halfAxis_two_pi : halfAxis v w (2 * Real.pi) = -v := by
  rw [halfAxis, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi,
    neg_one_smul, zero_smul, add_zero]

def planeRotation (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  (ℝ ∙ halfAxis v w t)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection

include hv hw hvw in
theorem planeRotation_v (t : ℝ) :
    planeRotation v w t v = Real.cos t • v + Real.sin t • w := by
  change (ℝ ∙ halfAxis v w t)ᗮ.reflection ((ℝ ∙ v)ᗮ.reflection v) = _
  rw [reflection_orthogonalComplement_singleton_eq_neg,
    hyperplane_apply _ (halfAxis_unit v w hv hw hvw t), inner_neg_right,
    halfAxis_inner_v v w hv hvw, halfAxis]
  conv_rhs => rw [← mul_div_cancel₀ t two_ne_zero,
    Real.cos_two_mul, Real.sin_two_mul]
  module

include hv hw hvw in
theorem planeRotation_w (t : ℝ) :
    planeRotation v w t w = (-Real.sin t) • v + Real.cos t • w := by
  change (ℝ ∙ halfAxis v w t)ᗮ.reflection ((ℝ ∙ v)ᗮ.reflection w) = _
  rw [hyperplane_apply v hv, hvw, mul_zero, zero_smul, sub_zero,
    hyperplane_apply _ (halfAxis_unit v w hv hw hvw t),
    halfAxis_inner_w v w hw hvw, halfAxis]
  conv_rhs => rw [← mul_div_cancel₀ t two_ne_zero,
    Real.cos_two_mul_eq_one_sub, Real.sin_two_mul]
  module

include hv hw hvw in
theorem planeRotation_fixed (t : ℝ) (x : V) (hxv : inner ℝ v x = 0) (hxw : inner ℝ w x = 0) :
    planeRotation v w t x = x := by
  change (ℝ ∙ halfAxis v w t)ᗮ.reflection ((ℝ ∙ v)ᗮ.reflection x) = x
  rw [hyperplane_apply v hv, hxv, mul_zero, zero_smul, sub_zero,
    hyperplane_apply _ (halfAxis_unit v w hv hw hvw t)]
  simp [halfAxis, inner_add_left, real_inner_smul_left, hxv, hxw]

theorem planeRotation_zero : planeRotation v w 0 = 1 := by
  simp only [planeRotation, halfAxis_zero, reflection_mul_reflection]

theorem planeRotation_two_pi : planeRotation v w (2 * Real.pi) = 1 := by
  have h : (ℝ ∙ -v) = ℝ ∙ v := by
    simpa only [neg_one_smul] using
      span_singleton_smul_eq (show IsUnit (-1 : ℝ) by simp) v
  simp only [planeRotation, halfAxis_two_pi, h, reflection_mul_reflection]

end Wormholes.PinPlus

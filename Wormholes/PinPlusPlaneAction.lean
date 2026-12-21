module

public import Wormholes.PinPlusPlaneRotation
import Mathlib.Tactic.Module

/-!
# The rotation action in an ordered orthonormal plane

The two plane coordinates obey the angle addition formulas, while
the perpendicular part is fixed. Each rotation is a product of two
reflections, so its determinant is one.
-/

public section

namespace Wormholes.PinPlus

open Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

include hv hw hvw

theorem planeRotation_add (s t : ℝ) :
    planeRotation v w (s + t) = planeRotation v w s * planeRotation v w t := by
  apply LinearIsometryEquiv.ext
  intro x
  let a := inner ℝ v x
  let b := inner ℝ w x
  let y := x - (a • v + b • w)
  have hyv : inner ℝ v y = 0 := by
    unfold y a b
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv, hvw, one_pow, mul_one,
      mul_zero, add_zero, sub_self]
  have hyw : inner ℝ w y = 0 := by
    have hwv := (real_inner_comm v w).trans hvw
    unfold y a b
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hw, hwv, one_pow,
      mul_zero, zero_add, mul_one, sub_self]
  have hx : x = y + (a • v + b • w) := (sub_add_cancel _ _).symm
  change planeRotation v w (s + t) x = planeRotation v w s (planeRotation v w t x)
  rw [hx]
  simp only [map_add, map_smul, planeRotation_v v w hv hw hvw, planeRotation_w v w hv hw hvw,
    planeRotation_fixed v w hv hw hvw _ y hyv hyw, Real.cos_add, Real.sin_add]
  module

theorem planeRotation_det [FiniteDimensional ℝ V] (t : ℝ) :
    LinearMap.det (planeRotation v w t).toLinearMap = 1 := by
  change LinearMap.det ((ℝ ∙ halfAxis v w t)ᗮ.reflection.toLinearMap.comp
    (ℝ ∙ v)ᗮ.reflection.toLinearMap) = 1
  rw [LinearMap.det_comp, hyperplane_det _ (halfAxis_unit v w hv hw hvw t),
    hyperplane_det v hv, neg_mul_neg, one_mul]

theorem planeRotation_add_full (t : ℝ) :
    planeRotation v w (t + 2 * Real.pi) = planeRotation v w t := by
  rw [planeRotation_add v w hv hw hvw, planeRotation_two_pi, mul_one]

theorem planeRotation_add_double (t : ℝ) :
    planeRotation v w (t + 4 * Real.pi) = planeRotation v w t := by
  rw [show t + 4 * Real.pi = t + 2 * Real.pi + 2 * Real.pi by ring,
    planeRotation_add_full v w hv hw hvw, planeRotation_add_full v w hv hw hvw]

end Wormholes.PinPlus

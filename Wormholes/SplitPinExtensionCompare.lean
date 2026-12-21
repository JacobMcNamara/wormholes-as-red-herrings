module

public import Wormholes.SplitPinExtensionBase

/-! # Grading and quaternion representatives of the two reflections -/

@[expose] public section

namespace Wormholes.SplitPinExtension

open PinPoint.Stable

theorem orientation_mul (h k : AxisStabilizer) :
    orientation (h * k) = (orientation h ^^ orientation k) := by
  exact congrArg Prod.fst (project_mul h.val k.val)

theorem orientation_alpha (h : AxisStabilizer) : orientation (alpha h) = orientation h := by
  change (project (auxiliaryLift * h.val * auxiliaryLift⁻¹)).1 = (project h.val).1
  rw [project_mul, project_mul, project_inv, project_auxiliaryLift]
  simp

/-- In the dimension-one model the even, or Spin, sector is exactly the
two central elements. -/
theorem orientation_even_iff (h : AxisStabilizer) : orientation h = false ↔ h = 1 ∨ h = deckH := by
  simp only [Subtype.ext_iff]
  change (project h.val).1 = false ↔ h.val = 1 ∨ h.val = deck
  obtain ⟨k, hk⟩ := exists_a h
  rw [hk]
  clear hk h
  revert k
  decide

theorem alpha_fixes_spin (h : AxisStabilizer) (hh : h = 1 ∨ h = deckH) : alpha h = h :=
  alpha_even h ((orientation_even_iff h).mpr hh)

/-- The quaternion auxiliary lift implements the grading automorphism. -/
theorem quaternion_conjugation (h : AxisStabilizer) : auxiliaryLift * h.val * auxiliaryLift⁻¹ =
    (alpha h).val := rfl

theorem quaternion_reversal_sq : auxiliaryLift * auxiliaryLift = deck := auxiliaryLift_sq

theorem quaternion_reversal_sq_ne_one : auxiliaryLift * auxiliaryLift ≠ 1 := by
  rw [quaternion_reversal_sq]
  exact deck_ne_one

/-- Combining the normal and auxiliary quaternion lifts reverses both axes. -/
theorem quaternion_combined_project : project (auxiliaryLift * tangentLift) = (true, true) := by decide

/-- The combined two-axis quaternion lift also squares to the nontrivial deck element. -/
theorem quaternion_combined_sq : (auxiliaryLift * tangentLift) ^ 2 = deck := by decide

theorem quaternion_combined_sq_ne_one : (auxiliaryLift * tangentLift) ^ 2 ≠ 1 := by
  rw [quaternion_combined_sq]
  exact deck_ne_one

end Wormholes.SplitPinExtension

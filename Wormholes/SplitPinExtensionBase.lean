module

public import Wormholes.StabilizedFrameCover
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The dimension-one Pin⁻ subgroup and the grading automorphism

This is an algebraic statement about the checked two-axis quaternion model.
The subgroup preserving the auxiliary axis is the four-element Pin⁻
model. Conjugation by the auxiliary lift fixes its even elements and
multiplies its odd elements by the central deck transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.SplitPinExtension

open PinPoint PinPoint.Stable

/-- Lifts preserving the auxiliary axis. -/
def normalSubgroup : Subgroup FrameLifts where
  carrier := {q | (project q).2 = false}
  one_mem' := by decide
  mul_mem' {x y} hx hy := by
    change (project (x * y)).2 = false
    rw [project_mul]
    change ((project x).2 ^^ (project y).2) = false
    rw [hx, hy]
    rfl
  inv_mem' {x} hx := by
    change (project x⁻¹).2 = false
    rwa [project_inv]

abbrev AxisStabilizer := ↥normalSubgroup

theorem exists_a (h : AxisStabilizer) : ∃ k : ZMod 4, h.val = QuaternionGroup.a k := by
  rcases h with ⟨q, hq⟩
  cases q with
  | a k => exact ⟨k, rfl⟩
  | xa k =>
    change true = false at hq
    contradiction

/-- The normal reflection lift has square equal to the spin deck element. -/
def normal : AxisStabilizer := ⟨tangentLift, by change (project tangentLift).2 = false; decide⟩

def deckH : AxisStabilizer := ⟨deck, by change (project deck).2 = false; decide⟩

@[simp] theorem normal_val : normal.val = tangentLift := rfl
@[simp] theorem deckH_val : deckH.val = deck := rfl

theorem normal_sq : normal * normal = deckH := Subtype.ext tangentLift_sq
theorem deckH_sq : deckH * deckH = 1 := Subtype.ext deck_sq
theorem deckH_ne_one : deckH ≠ 1 := fun h => deck_ne_one (congrArg Subtype.val h)

/-- The first projection is the orientation character of the normal subgroup. -/
def orientation (h : AxisStabilizer) : Bool := (project h.val).1

theorem aux_conj_mem (h : AxisStabilizer) : auxiliaryLift * h.val * auxiliaryLift⁻¹ ∈ normalSubgroup := by
  change (project (auxiliaryLift * h.val * auxiliaryLift⁻¹)).2 = false
  rw [project_mul, project_mul, project_inv, project_auxiliaryLift]
  have hh : (project h.val).2 = false := h.property
  simp [hh]

theorem aux_conj_inv_mem (h : AxisStabilizer) : auxiliaryLift⁻¹ * h.val * auxiliaryLift ∈ normalSubgroup := by
  change (project (auxiliaryLift⁻¹ * h.val * auxiliaryLift)).2 = false
  rw [project_mul, project_mul, project_inv, project_auxiliaryLift]
  have hh : (project h.val).2 = false := h.property
  simp [hh]

/-- The grading automorphism implemented by conjugation with the auxiliary lift. -/
def alpha : MulAut AxisStabilizer where
  toFun h := ⟨auxiliaryLift * h.val * auxiliaryLift⁻¹, aux_conj_mem h⟩
  invFun h := ⟨auxiliaryLift⁻¹ * h.val * auxiliaryLift, aux_conj_inv_mem h⟩
  left_inv h := by apply Subtype.ext; change auxiliaryLift⁻¹ * (auxiliaryLift * h.val * auxiliaryLift⁻¹) * auxiliaryLift = h.val; group
  right_inv h := by apply Subtype.ext; change auxiliaryLift * (auxiliaryLift⁻¹ * h.val * auxiliaryLift) * auxiliaryLift⁻¹ = h.val; group
  map_mul' x y := by
    apply Subtype.ext
    exact (MulAut.conj auxiliaryLift).map_mul x.val y.val

@[simp] theorem alpha_val (h : AxisStabilizer) : (alpha h).val = auxiliaryLift * h.val * auxiliaryLift⁻¹ := rfl

theorem alpha_eq_inv (h : AxisStabilizer) : alpha h = h⁻¹ := by
  apply Subtype.ext
  change auxiliaryLift * h.val * auxiliaryLift⁻¹ = h.val⁻¹
  obtain ⟨k, hk⟩ := exists_a h
  rw [hk]
  clear hk h
  revert k
  decide

theorem alpha_sq : alpha * alpha = 1 := by
  apply MulEquiv.ext
  intro h
  change alpha (alpha h) = h
  rw [alpha_eq_inv, alpha_eq_inv, _root_.inv_inv]

/-- The Freed--Hopkins grading formula on this Pin⁻ subgroup. -/
theorem alpha_orientation (h : AxisStabilizer) : alpha h = (if orientation h then deckH else 1) * h := by
  apply Subtype.ext
  simp only [alpha_val, Subgroup.coe_mul, apply_ite, deckH_val, Subgroup.coe_one]
  change auxiliaryLift * h.val * auxiliaryLift⁻¹ = (if (project h.val).1 then deck else 1) * h.val
  obtain ⟨k, hk⟩ := exists_a h
  rw [hk]
  clear hk h
  revert k
  decide

theorem alpha_even (h : AxisStabilizer) (hh : orientation h = false) : alpha h = h := by
  simpa [hh] using alpha_orientation h

theorem alpha_odd (h : AxisStabilizer) (hh : orientation h = true) : alpha h = deckH * h := by
  simpa [hh] using alpha_orientation h

@[simp] theorem orientation_normal : orientation normal = true := by decide
@[simp] theorem orientation_deck : orientation deckH = false := by decide

theorem alpha_normal : alpha normal = deckH * normal := alpha_odd normal orientation_normal
theorem alpha_deck : alpha deckH = deckH := alpha_even deckH orientation_deck

end Wormholes.SplitPinExtension

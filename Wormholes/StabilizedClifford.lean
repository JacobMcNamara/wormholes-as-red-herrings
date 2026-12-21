module

public import Wormholes.StabilizedFrame

/-!
# Quaternion lifts in the negative real Clifford plane

The tangent and auxiliary axes generate a quaternion subgroup. We first
construct its map into the algebra and distinguish the two scalar lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPoint.Stable

open CliffordAlgebra

def plane : QuadraticForm ℝ (ℝ × ℝ) := CliffordAlgebraQuaternion.Q (-1) (-1)

theorem plane_apply (v : ℝ × ℝ) : plane v = -(v.1 ^ 2 + v.2 ^ 2) := by
  rw [plane, CliffordAlgebraQuaternion.Q_apply]
  ring

def tangent : CliffordAlgebra plane := ι plane (1, 0)
def auxiliary : CliffordAlgebra plane := ι plane (0, 1)

theorem tangent_sq : tangent * tangent = -1 := by
  rw [tangent, ι_sq_scalar, plane_apply]
  simp

theorem auxiliary_sq : auxiliary * auxiliary = -1 := by
  rw [auxiliary, ι_sq_scalar, plane_apply]
  simp

theorem axes_anticommute : auxiliary * tangent = -(tangent * auxiliary) := by
  rw [auxiliary, tangent, eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, QuadraticMap.polar]
  simp [plane_apply]

/-- Powers of the first generator with exponents taken modulo four. -/
def tangentPower (k : ZMod 4) : CliffordAlgebra plane := tangent ^ k.val

theorem tangentPower_zero : tangentPower 0 = 1 := pow_zero _
theorem tangentPower_one : tangentPower 1 = tangent := pow_one _
theorem tangentPower_two : tangentPower 2 = -1 := (sq _).trans tangent_sq
theorem tangentPower_three : tangentPower 3 = -tangent := by
  change tangent ^ (2 + 1) = _
  rw [pow_succ, sq, tangent_sq, neg_one_mul]

theorem tangentPower_add (k l : ZMod 4) :
    tangentPower (k + l) = tangentPower k * tangentPower l := by
  have h4 : tangent ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, sq tangent, tangent_sq, sq, neg_mul_neg, one_mul]
  have hmod (n : ℕ) : tangent ^ (n % 4) = tangent ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, h4, one_pow, mul_one]
  rw [tangentPower, ZMod.val_add, hmod, pow_add]
  rfl

theorem tangentPower_auxiliary (k : ZMod 4) :
    tangentPower k * auxiliary = auxiliary * tangentPower (-k) := by
  have all : ∀ l : ZMod 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
  rcases all k with rfl | rfl | rfl | rfl
  · rw [neg_zero, tangentPower_zero, one_mul, mul_one]
  · rw [show (-1 : ZMod 4) = 3 by decide, tangentPower_one, tangentPower_three, mul_neg,
      axes_anticommute, neg_neg]
  · rw [show (-2 : ZMod 4) = 2 by decide, tangentPower_two, neg_one_mul, mul_neg_one]
  · rw [show (-3 : ZMod 4) = 1 by decide, tangentPower_three, tangentPower_one, neg_mul,
      axes_anticommute]

def cliffordCoeff : FrameLifts → CliffordAlgebra plane
  | .a k => tangentPower k
  | .xa k => auxiliary * tangentPower k

theorem cliffordCoeff_mul (q r : FrameLifts) :
    cliffordCoeff (q * r) = cliffordCoeff q * cliffordCoeff r := by
  have h (k l : ZMod 4) :
      auxiliary * tangentPower (l - k) = tangentPower k * (auxiliary * tangentPower l) := by
    rw [sub_eq_add_neg, add_comm, tangentPower_add, ← mul_assoc, ← tangentPower_auxiliary,
      mul_assoc]
  cases q with
  | a k =>
    cases r with
    | a l => exact tangentPower_add k l
    | xa l => exact h k l
  | xa k =>
    cases r with
    | a l =>
      change auxiliary * tangentPower (k + l) = _
      rw [tangentPower_add, ← mul_assoc]
      rfl
    | xa l =>
      change tangentPower (2 + l - k) =
        auxiliary * tangentPower k * (auxiliary * tangentPower l)
      rw [add_sub_assoc, tangentPower_add, tangentPower_two, ← auxiliary_sq,
        mul_assoc, h, ← mul_assoc]

/-- The lifts of the two diagonal reflections act by the respective unit vectors. -/
def clifford : FrameLifts →* CliffordAlgebra plane where
  toFun := cliffordCoeff
  map_one' := tangentPower_zero
  map_mul' := cliffordCoeff_mul

@[simp] theorem clifford_tangentLift : clifford tangentLift = tangent := tangentPower_one
@[simp] theorem clifford_auxiliaryLift : clifford auxiliaryLift = auxiliary := by
  change auxiliary * tangentPower 0 = _
  rw [tangentPower_zero, mul_one]
@[simp] theorem clifford_deck : clifford deck = -1 := tangentPower_two

theorem clifford_injective : Function.Injective clifford := by
  have hdeck : clifford deck ≠ 1 := by
    rw [clifford_deck]
    have h : (-1 : ℝ) ≠ 1 := by norm_num
    simpa only [map_neg, map_one] using (algebraMap ℝ (CliffordAlgebra plane)).injective.ne h
  rw [injective_iff_map_eq_one]
  intro q hq
  by_cases e : project q = (false, false)
  · rcases (project_fiber q 1).mp (e.trans project_one.symm) with rfl | rfl
    · rfl
    · rw [one_mul] at hq
      exact (hdeck hq).elim
  · apply False.elim
    apply hdeck
    rw [← square_of_reversal q e, map_mul, hq, one_mul]

/-- Induction by the two generating reflections using their positive powers. -/
theorem axes_induction {P : FrameLifts → Prop} (one : P 1) (hi : P tangentLift) (hj : P auxiliaryLift)
    (mul : ∀ q r, P q → P r → P (q * r)) (q : FrameLifts) : P q := by
  have hp (n : ℕ) : P (tangentLift ^ n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hi
  have ha (k : ZMod (2 * 2)) : P (.a k) := by
    simpa only [tangentLift, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val] using hp k.val
  cases q with
  | a k => exact ha k
  | xa k => simpa only [auxiliaryLift, QuaternionGroup.xa_mul_a, zero_add] using mul _ _ hj (ha k)

end Wormholes.PinPoint.Stable

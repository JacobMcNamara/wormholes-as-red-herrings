module

public import Wormholes.PinPlusClifford
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The orthogonal action covered by the stabilized lift

Conjugation reflects the original space across the hyperplane perpendicular
to the normal. When the other summand is a line, the action negates all
three copies of the line.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Remove the normal component to reduce the claim to the action on the
normal and on the orthogonal complement of all four axes. -/
theorem Frame.rotation_reflect (p : Frame E) (v : E)
    (ha : inner ℝ p.firstAxis v = 0) (hb : inner ℝ p.secondAxis v = 0) (hc : inner ℝ p.thirdAxis v = 0) :
    p.rotation * ι (form E) v * reverse p.rotation =
      ι (form E) (v - (2 * inner ℝ p.normal v) • p.normal) := by
  have h := p.rotation_fixed (v - inner ℝ p.normal v • p.normal)
    (by rw [inner_sub_right, inner_smul_right, p.nn, mul_one, sub_self])
    (by rw [inner_sub_right, inner_smul_right, real_inner_comm p.normal p.firstAxis, p.na, ha, mul_zero,
      sub_zero])
    (by rw [inner_sub_right, inner_smul_right, real_inner_comm p.normal p.secondAxis, p.nb, hb, mul_zero,
      sub_zero])
    (by rw [inner_sub_right, inner_smul_right, real_inner_comm p.normal p.thirdAxis, p.nc, hc, mul_zero,
      sub_zero])
  rw [map_sub, map_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    p.rotation_axes p.normal (by simp), map_neg, smul_neg] at h
  rw [sub_neg_eq_add, eq_sub_iff_add_eq.symm] at h
  rw [h, sub_sub, ← add_smul, ← two_mul, map_sub, map_smul]

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

private theorem left_smul {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (r : ℝ) (x : X) :
    left (r • x) = r • (left x : WithLp 2 (X × Y)) := by
  rw [left, left, ← WithLp.toLp_smul]
  simp

private theorem right_smul {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (r : ℝ) (y : Y) :
    right (r • y) = r • (right y : WithLp 2 (X × Y)) := by
  rw [right, right, ← WithLp.toLp_smul]
  simp

private theorem left_sub {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (x y : X) :
    left (x - y) = (left x : WithLp 2 (X × Y)) - left y := by
  rw [left, left, left, ← WithLp.toLp_sub]
  simp

private theorem left_add_right {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (z : WithLp 2 (X × Y)) : left z.ofLp.1 + right z.ofLp.2 = z := by
  rw [left, right, ← WithLp.toLp_add]
  simp
  rfl

private theorem right_add {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (y z : Y) :
    right (y + z) = (right y : WithLp 2 (X × Y)) + right z := by
  rw [right, right, right, ← WithLp.toLp_add]
  simp

variable (n : V) (unitVector : L) (hn : ‖n‖ = 1) (hd : ‖unitVector‖ = 1)
local notation "ιₛ" => ι (form (Stabilized V L))

include hn hd

/-- The spin lift covers the normal reflection on the original summand. -/
theorem rho_reflection (v : V) :
    rho n unitVector * ιₛ (left v) * reverse (rho n unitVector) =
      ιₛ (left (v - (2 * inner ℝ n v) • n)) := by
  let p := stabilizedFrame n unitVector hn hd
  have h : inner ℝ p.normal (left v) = inner ℝ n v := by simp [p, stabilizedFrame, left]
  rw [left_sub, left_smul, ← h]
  exact p.rotation_reflect (left v)
    (by simp [p, stabilizedFrame, left, right])
    (by simp [p, stabilizedFrame, left, right])
    (by simp [p, stabilizedFrame, left, right])

/-- Each of the three one-dimensional summands acquires the determinant sign. -/
theorem rho_determinant_axes (hL : Module.finrank ℝ L = 1) (u : L) :
    ∀ v ∈ ({right (left u), right (right (left u)), right (right (right u))} :
      Set (Stabilized V L)), rho n unitVector * ιₛ v * reverse (rho n unitVector) = ιₛ (-v) := by
  have hd0 : unitVector ≠ 0 := by
    intro he
    rw [he, norm_zero] at hd
    exact zero_ne_one hd
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' unitVector hd0).mp hL u
  let p := stabilizedFrame n unitVector hn hd
  have h (w : Stabilized V L) (hw : w ∈ ({p.normal, p.firstAxis, p.secondAxis, p.thirdAxis} :
    Set (Stabilized V L))) :
      p.rotation * ιₛ (r • w) * reverse p.rotation = ιₛ (-(r • w)) := by
    rw [map_neg, map_smul, mul_smul_comm, smul_mul_assoc, p.rotation_axes w hw,
      map_neg, smul_neg]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, left_smul, right_smul] at hv
  rcases hv with rfl | rfl | rfl
  · exact h p.firstAxis (by simp)
  · exact h p.secondAxis (by simp)
  · exact h p.thirdAxis (by simp)

/-- The determinant of a hyperplane reflection is negative, so conjugation
acts by minus the identity on the three determinant summands together. -/
theorem rho_determinant (hL : Module.finrank ℝ L = 1) (y : WithLp 2 (L × WithLp 2 (L × L))) :
    rho n unitVector * ιₛ (right y) * reverse (rho n unitVector) = ιₛ (-(right y)) := by
  have h₁ := rho_determinant_axes n unitVector hn hd hL y.ofLp.1
    (right (left y.ofLp.1)) (by simp)
  have h₂ := rho_determinant_axes n unitVector hn hd hL y.ofLp.2.ofLp.1
    (right (right (left y.ofLp.2.ofLp.1))) (by simp)
  have h₃ := rho_determinant_axes n unitVector hn hd hL y.ofLp.2.ofLp.2
    (right (right (right y.ofLp.2.ofLp.2))) (by simp)
  have hy : (right y : Stabilized V L) = right (left y.ofLp.1) +
      (right (right (left y.ofLp.2.ofLp.1)) + right (right (right y.ofLp.2.ofLp.2))) := by
    simp only [← right_add, left_add_right]
  rw [hy, map_neg, map_add, map_add, mul_add, mul_add, add_mul, add_mul,
    h₁, h₂, h₃, map_neg, map_neg, map_neg, neg_add, neg_add]

/-- On an arbitrary stabilized vector, the action is the block sum of
the reflection in the normal and minus the identity on the three lines. -/
theorem rho_action (hL : Module.finrank ℝ L = 1) (x : Stabilized V L) :
    rho n unitVector * ιₛ x * reverse (rho n unitVector) =
      ιₛ (left (x.ofLp.1 - (2 * inner ℝ n x.ofLp.1) • n) - right x.ofLp.2) := by
  conv_lhs => rw [← left_add_right x]
  rw [map_add, mul_add, add_mul, rho_reflection n unitVector hn hd, rho_determinant n unitVector hn hd hL,
    map_neg, map_sub, ← sub_eq_add_neg]

end Wormholes.PinPlus

module

public import Wormholes.PinPlusPullback

/-!
# Compatibility of the lifted π rotations on overlaps

Let a change of orthogonal coordinates act on the normal and on the
determinant line. The two local lifts intertwine the spin transition
itself, even when it projects to an orientation-reversing map.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "j" => ι (form (Stabilized V L))

variable {f : V ≃ₗᵢ[ℝ] V} {y : spinGroup (form (Stabilized V L))}
local notation "δ" => LinearMap.det f.toLinearMap
local notation "D" => WithLp 2 (L × WithLp 2 (L × L))

private theorem pass_vector (hy : coversBlock f y) (z : StabilizedSpace) :
    y.val * j z = j (left (f z.ofLp.1) + right (δ • z.ofLp.2)) * y.val := by
  have hr : reverse y.val * y.val = 1 := by
    have he := spinGroup.star_mul_self_of_mem y.property
    rwa [CliffordAlgebra.star_def, spinGroup.involute_eq y.property] at he
  rw [← hy z, mul_assoc _ (reverse y.val), hr, mul_one]

private theorem pass_left (hy : coversBlock f y) (n : V) :
    y.val * j (left n) = j (left (f n)) * y.val := by
  rw [pass_vector hy]
  simp [left, right, show (WithLp.toLp 2 ((0 : V), (0 : D)) : StabilizedSpace) = 0 from rfl]

private theorem pass_right (hy : coversBlock f y) (a : D) :
    y.val * j (right a) = j (right (δ • a)) * y.val := by
  rw [pass_vector hy]
  simp [left, right, show (WithLp.toLp 2 ((0 : V), (0 : D)) : StabilizedSpace) = 0 from rfl]

private theorem pass_mul {z a b c e : C[StabilizedSpace]}
    (ha : z * a = c * z) (hb : z * b = e * z) : z * (a * b) = c * e * z := by
  rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

private theorem left_scale {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (r : ℝ) (x : A) :
    r • (left x : WithLp 2 (A × B)) = left (r • x) := by
  rw [left, left, ← WithLp.toLp_smul]
  simp

private theorem right_scale {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (r : ℝ) (x : B) :
    r • (right x : WithLp 2 (A × B)) = right (r • x) := by
  rw [right, right, ← WithLp.toLp_smul]
  simp

theorem coversBlock.rho_intertwines (hy : coversBlock f y) (n : V) (a : L) :
    y.val * rho n a = rho (f n) (δ • a) * y.val := by
  have ha := pass_right hy (left a)
  have hb := pass_right hy (right (left a))
  have hc := pass_right hy (right (right a))
  simp only [left_scale, right_scale] at ha hb hc
  exact pass_mul (pass_mul (pass_left hy n) ha) (pass_mul hb hc)

theorem coversBlock.rho_overlap (hy : coversBlock f y) {n n' : V} {a a' : L}
    (hn : f n = n') (ha : δ • a = a') :
    y.val * rho n a = rho n' a' * y.val := by
  rw [hy.rho_intertwines, hn, ha]

theorem coversBlock.rho_overlap_opposite (hy : coversBlock f y) {n n' : V} {a a' : L}
    (hn : f n = -n') (ha : δ • a = -a') :
    y.val * rho n a = rho n' a' * y.val := by
  rw [hy.rho_intertwines, hn, ha, rho_neg_both]

theorem coversBlock.rho_overlap_orientation (hy : coversBlock f y) {n n' : V} {a a' : L}
    (hn : f n = n') (ha : δ • a = -a') :
    y.val * rho n a = -(rho n' a' * y.val) := by
  rw [hy.rho_intertwines, hn, ha, rho_neg_det, neg_mul]

end Wormholes.PinPlus

module

public import Wormholes.PinPlusOrthogonal
public import Wormholes.PinPlusReflection
public import Wormholes.PinPlusHyperplane
public import Wormholes.PinPlusLift

/-!
# The three determinant summands for every Pin⁺ lift

The stabilized spin element covers the orthogonal transformation on the
original space and its determinant on each of the three auxiliary lines.
The formula follows by composing the actions of the lifted reflections.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra Submodule

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "StabilizedSpace" => Stabilized V L
local notation "j" => ι (form (Stabilized V L))

private def blocks (f : V ≃ₗᵢ[ℝ] V) (z : StabilizedSpace) : StabilizedSpace :=
  WithLp.toLp 2 (f z.ofLp.1, LinearMap.det f.toLinearMap • z.ofLp.2)

private theorem blocks_one (z : StabilizedSpace) : blocks 1 z = z := by
  change WithLp.toLp 2 (z.ofLp.1, LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • z.ofLp.2) = z
  rw [LinearMap.det_id, one_smul]

private theorem blocks_mul (f g : V ≃ₗᵢ[ℝ] V) (z : StabilizedSpace) :
    blocks (f * g) z = blocks f (blocks g z) := by
  have h : LinearMap.det (f * g).toLinearMap =
      LinearMap.det f.toLinearMap * LinearMap.det g.toLinearMap :=
    LinearMap.det_comp f.toLinearMap g.toLinearMap
  rw [blocks, h, mul_smul]
  rfl

private theorem blocks_eq (f : V ≃ₗᵢ[ℝ] V) (z : StabilizedSpace) :
    blocks f z = left (f z.ofLp.1) + right (LinearMap.det f.toLinearMap • z.ofLp.2) := by
  rw [blocks, left, right, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem negate_right {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (y : Y) :
    right (-y) = -(right y : WithLp 2 (X × Y)) := by
  rw [right, right, ← WithLp.toLp_neg]
  simp

variable [FiniteDimensional ℝ V]

private theorem blocks_reflection (n : V) (hn : ‖n‖ = 1) (z : StabilizedSpace) :
    blocks ((ℝ ∙ n)ᗮ.reflection) z =
      left (z.ofLp.1 - (2 * inner ℝ n z.ofLp.1) • n) - right z.ofLp.2 := by
  rw [blocks_eq, hyperplane_apply n hn, hyperplane_det n hn, neg_one_smul, negate_right,
    ← sub_eq_add_neg]

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

local notation "φ" => stabilize V unitVector hd
local notation "π₊" => pinProjection V

include hL

private theorem stabilize_blocks (x : pinPlus V) (z : StabilizedSpace) :
    φ x.val * j z * reverse (φ x.val) = j (blocks (π₊ x) z) := by
  obtain ⟨x, hx⟩ := x
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_left with
  | one =>
    change φ 1 * j z * reverse (φ 1) = j (blocks (π₊ 1) z)
    rw [map_one, reverse.map_one, one_mul, mul_one, map_one, blocks_one]
  | mul_left x hx y hy ih =>
    rcases hx with ⟨n, hn, rfl⟩
    let a : pinPlus V := ⟨y, hy⟩
    change φ y * j z * reverse (φ y) = j (blocks (π₊ a) z) at ih
    change φ (ι (form V) n * y) * j z * reverse (φ (ι (form V) n * y)) =
      j (blocks (π₊ (reflectionLift n hn * a)) z)
    rw [map_mul, reverse.map_mul, stabilize_ι, map_mul, pinProjection_reflection, blocks_mul,
      blocks_reflection n hn, ← rho_action n unitVector hn hd hL, ← ih]
    simp only [mul_assoc]

/-- On the base space the stabilized spin action is the Pin projection.
On the three lines it is the direct sum of three determinant actions. -/
theorem stabilize_action (x : pinPlus V) (z : StabilizedSpace) :
    φ x.val * j z * reverse (φ x.val) =
      j (left (π₊ x z.ofLp.1) + right (LinearMap.det (π₊ x).toLinearMap • z.ofLp.2)) := by
  rw [stabilize_blocks unitVector hd hL, blocks_eq]

end Wormholes.PinPlus

module

public import Wormholes.PinPlusLift
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The Pin⁺ group acts on the original real inner-product space

Twisted Clifford conjugation by a unit vector is the reflection in its
orthogonal hyperplane. Multiplication composes these reflections. Since
the Clifford vector inclusion is injective, the resulting orthogonal
transformation depends only on the product.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "C" => CliffordAlgebra (form V)
local notation "i" => ι (form V)

theorem vector_injective : Function.Injective (ι (form V)) := by
  intro v w h
  have hv : i (v - w) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply (algebraMap ℝ C).injective
  rw [← form_apply, ← ι_sq_scalar, hv, zero_mul, map_zero]

private theorem form_polar (n v : V) :
    QuadraticMap.polar (form V) n v = 2 * inner ℝ n v := by
  rw [QuadraticMap.polar]
  simp only [form_apply, inner_add_left, inner_add_right, real_inner_comm n v, two_mul]
  abel

theorem vector_reflection (n : V) (hn : ‖n‖ = 1) (v : V) :
    involute (i n) * i v * reverse (i n) = i ((ℝ ∙ n)ᗮ.reflection v) := by
  rw [involute_ι, reverse_ι, neg_mul, neg_mul, ι_mul_ι_mul_ι, form_polar,
    form_apply, real_inner_self_eq_norm_sq, hn, one_pow, one_smul,
    reflection_orthogonal_apply, reflection_singleton_apply, map_neg]
  simp [hn, two_mul, add_smul, two_smul]

theorem twisted_action_mul (x y : C) (f g : V ≃ₗᵢ[ℝ] V)
    (hf : ∀ v : V, involute x * i v * reverse x = i (f v))
    (hg : ∀ v : V, involute y * i v * reverse y = i (g v)) (v : V) :
    involute (x * y) * i v * reverse (x * y) = i ((f * g) v) := by
  change _ = i (f (g v))
  rw [← hf, ← hg, map_mul, reverse.map_mul]
  simp only [mul_assoc]

private theorem action_exists {x : C} (hx : x ∈ pinPlus V) :
    ∃ f : V ≃ₗᵢ[ℝ] V, ∀ v : V, involute x * i v * reverse x = i (f v) := by
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_left with
  | one =>
    refine ⟨1, fun v => ?_⟩
    rw [map_one, reverse.map_one, one_mul, mul_one]
    rfl
  | mul_left x hx y _ ih =>
    rcases hx with ⟨n, hn, rfl⟩
    obtain ⟨g, hg⟩ := ih
    exact ⟨(ℝ ∙ n)ᗮ.reflection * g, twisted_action_mul _ _ _ _ (vector_reflection n hn) hg⟩

theorem pinProjection_existsUnique (x : pinPlus V) :
    ∃! f : V ≃ₗᵢ[ℝ] V, ∀ v : V, involute x.val * i v * reverse x.val = i (f v) := by
  obtain ⟨f, hf⟩ := action_exists x.property
  refine ⟨f, hf, fun g hg => LinearIsometryEquiv.ext fun v => ?_⟩
  exact vector_injective ((hg v).symm.trans (hf v))

/-- The orthogonal action of the Pin⁺ group by twisted conjugation. -/
def pinProjection (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : pinPlus V →* (V ≃ₗᵢ[ℝ] V) where
  toFun x := (pinProjection_existsUnique x).exists.choose
  map_one' := by
    apply (pinProjection_existsUnique (1 : pinPlus V)).unique
      (pinProjection_existsUnique (1 : pinPlus V)).exists.choose_spec
    intro v
    change involute (1 : CliffordAlgebra (form V)) * ι (form V) v * reverse 1 = ι (form V) v
    rw [map_one, reverse.map_one, one_mul, mul_one]
  map_mul' x y :=
    (pinProjection_existsUnique (x * y)).unique
      (pinProjection_existsUnique (x * y)).exists.choose_spec
      (twisted_action_mul x.val y.val _ _ (pinProjection_existsUnique x).exists.choose_spec
        (pinProjection_existsUnique y).exists.choose_spec)

variable [FiniteDimensional ℝ V]

theorem pinProjection_action (x : pinPlus V) (v : V) :
    involute x.val * i v * reverse x.val = i (pinProjection V x v) :=
  (pinProjection_existsUnique x).exists.choose_spec v

theorem pinProjection_reflection (n : V) (hn : ‖n‖ = 1) :
    pinProjection V (reflectionLift n hn) = (ℝ ∙ n)ᗮ.reflection :=
  (pinProjection_existsUnique (reflectionLift n hn)).unique
    (pinProjection_action (reflectionLift n hn)) (vector_reflection n hn)

end Wormholes.PinPlus

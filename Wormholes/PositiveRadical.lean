module

public import Wormholes.FormRadical

/-!
# Diagonal tests for the null space of a positive real form
-/

@[expose] public noncomputable section

namespace Wormholes.FormRadical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x)

include hs hp in
theorem mem_ker_iff_diagonal (x : V) : x ∈ LinearMap.ker b ↔ b x x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    rw [h, LinearMap.zero_apply]
  · intro h
    ext y
    change b x y = 0
    by_contra hn
    let c := (-1 - b y y) / (2 * b x y)
    have he : c * (2 * b x y) = -1 - b y y := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
    have h₁ := hp (c • x + y)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      h, hs y x] at h₁
    nlinarith

include hs hp in
theorem both_mem_iff_sum (x : V × V) :
    x.1 ∈ LinearMap.ker b ∧ x.2 ∈ LinearMap.ker b ↔ b x.1 x.1 + b x.2 x.2 = 0 := by
  rw [mem_ker_iff_diagonal b hs hp, mem_ker_iff_diagonal b hs hp]
  exact (add_eq_zero_iff_of_nonneg (hp _) (hp _)).symm


end Wormholes.FormRadical

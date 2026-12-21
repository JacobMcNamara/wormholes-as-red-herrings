module

public import Mathlib

/-!
# Representation of a contractive pairing

For fixed `x`, conjugating the second argument's functional gives a bounded
linear functional on `K`. Its Riesz vector has norm at most `‖x‖`. The
coefficient identities then imply linearity in `x`.
-/

public section

namespace Wormholes

open InnerProductSpace

theorem exists_map_of_contractive_pairing {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : H → K → ℂ)
    (hadd : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (hsmul : ∀ (c : ℂ) x y, b (c • x) y = c * b x y)
    (hadd' : ∀ x y y', b x (y + y') = b x y + b x y')
    (hsmul' : ∀ (c : ℂ) x y, b x (c • y) = star c * b x y)
    (hbound : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖) :
    ∃ T : H →L[ℂ] K, ‖T‖ ≤ 1 ∧ ∀ x y, inner ℂ y (T x) = b x y := by
  let L (x : H) : K →ₗ[ℂ] ℂ :=
    { toFun := fun y => star (b x y)
      map_add' := by
        intro y y'
        rw [hadd', star_add]
      map_smul' := by
        intro c y
        change star (b x (c • y)) = c * star (b x y)
        rw [hsmul', star_mul, star_star, mul_comm] }
  have hL (x : H) (y : K) : ‖L x y‖ ≤ ‖x‖ * ‖y‖ := by
    change ‖star (b x y)‖ ≤ _
    rw [norm_star]
    exact hbound x y
  let t (x : H) := (toDual ℂ K).symm ((L x).mkContinuous ‖x‖ (hL x))
  have ht (x : H) (y : K) : inner ℂ y (t x) = b x y := by
    unfold t
    rw [← inner_conj_symm, toDual_symm_apply]
    exact star_star (b x y)
  let T : H →ₗ[ℂ] K :=
    { toFun := t
      map_add' := by
        intro x x'
        apply ext_inner_left ℂ
        intro y
        rw [inner_add_right, ht, ht, ht, hadd]
      map_smul' := by
        intro c x
        apply ext_inner_left ℂ
        intro y
        rw [RingHom.id_apply, inner_smul_right, ht, ht, hsmul] }
  have hT (x : H) : ‖T x‖ ≤ 1 * ‖x‖ := by
    change ‖(toDual ℂ K).symm ((L x).mkContinuous ‖x‖ (hL x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact (L x).mkContinuous_norm_le (norm_nonneg x) (hL x)
  exact ⟨T.mkContinuous 1 hT, T.mkContinuous_norm_le zero_le_one hT, ht⟩

end Wormholes

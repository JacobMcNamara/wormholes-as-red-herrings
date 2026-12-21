module

public import Mathlib

/-!
# Reflection on a one-dimensional complex state space

The conjugated reflection followed around the circle cannot act by
minus the double identification when an antiunitary involution is
natural for that reflection. The proof uses only the scalar on one line.
-/

@[expose] public section

namespace Wormholes

variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- A local obstruction. The two antiunitaries act on the original and
conjugate lines, and `κ` is the prescribed double identification. -/
theorem no_involutive_reflection_on_line
    (dim : Module.finrank ℂ H = 1)
    (r : H ≃ₗᵢ[ℂ] K) (s : K ≃ₗᵢ[ℂ] L) (κ : H ≃ₗᵢ[ℂ] L)
    (T : H ≃ₗᵢ⋆[ℂ] K) (V : K ≃ₗᵢ⋆[ℂ] L)
    (hn : ∀ x, s (T x) = V (r x))
    (hi : ∀ x, V (T x) = κ x)
    (ho : ∀ x, s (r x) = -(κ x)) : False := by
  obtain ⟨x, hx, span⟩ := finrank_eq_one_iff'.mp dim
  obtain ⟨c, hc⟩ := span (T.symm (r x))
  have h : T (c • x) = r x := by rw [hc, T.apply_symm_apply]
  have he : ((starRingEnd ℂ) c * c) • κ x = (-1 : ℂ) • κ x := by
    rw [mul_smul, ← map_smul κ, ← hi, h, ← map_smulₛₗ V, ← map_smul r,
      ← hn, h, ho, neg_smul, one_smul]
  have hx' : κ x ≠ 0 := fun h => hx (κ.injective (h.trans (map_zero κ).symm))
  have hre := congrArg Complex.re (smul_left_injective ℂ hx' he)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.one_re] at hre
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

end Wormholes

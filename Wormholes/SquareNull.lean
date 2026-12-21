module

public import Mathlib

/-!
# Null vectors for positive moment forms

Positivity on every real linear combination forces a vector of zero square
moment to have zero mixed moment. The finite-support version only requires
positivity within the prescribed finite-dimensional polynomial subspace.
-/

@[expose] public section

namespace Wormholes

theorem moment_null_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : A →ₗ[ℝ] ℝ) (p q : A)
    (h : ∀ r : ℝ, 0 ≤ L ((p + r • q) * (p + r • q)))
    (hq : L (q * q) = 0) : L (p * q) = 0 := by
  have hexpand (r : ℝ) :
      L ((p + r • q) * (p + r • q)) = L (p * p) + 2 * r * L (p * q) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, mul_comm q p, hq, mul_zero]
    ring
  by_contra hn
  have hr := h (-(L (p * p) + 1) / (2 * L (p * q)))
  rw [hexpand] at hr
  have heq : L (p * p) + 2 * (-(L (p * p) + 1) / (2 * L (p * q))) *
      L (p * q) = -1 := by
    field_simp
    ring
  rw [heq] at hr
  norm_num at hr

theorem moment_finite_null_mul {I : Type*}
    (L : MvPolynomial I ℝ →ₗ[ℝ] ℝ) (s : Finset (I →₀ ℕ))
    (h : ∀ p : MvPolynomial I ℝ, p.support ⊆ s → 0 ≤ L (p * p))
    (p q : MvPolynomial I ℝ) (hp : p.support ⊆ s) (hq : q.support ⊆ s)
    (hz : L (q * q) = 0) : L (p * q) = 0 := by
  classical
  apply moment_null_mul L p q ?_ hz
  intro r
  apply h
  exact MvPolynomial.support_add.trans
    (Finset.union_subset hp (MvPolynomial.support_smul.trans hq))

end Wormholes

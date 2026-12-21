module

public import Mathlib

/-!
# Polynomial moment arrays

An array indexed by monomials determines a real linear functional.
The vanishing of generator multiples can be checked by a finite
convolution of the array with each generator's coefficient list.
-/

@[expose] public noncomputable section

namespace Wormholes

open MvPolynomial
open scoped Classical

variable {I : Type*}

def momentLinear (m : (I →₀ ℕ) → ℝ) : MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials I ℝ).constr ℝ m

theorem momentLinear_unit (m : (I →₀ ℕ) → ℝ) (a : I →₀ ℕ) :
    momentLinear m (monomial a 1) = m a := by
  change momentLinear m ((basisMonomials I ℝ) a) = _
  exact Module.Basis.constr_basis _ _ _ _

theorem momentLinear_monomial (m : (I →₀ ℕ) → ℝ) (a : I →₀ ℕ) (r : ℝ) :
    momentLinear m (monomial a r) = r * m a := by
  have e : monomial a r = r • monomial a (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, momentLinear_unit, smul_eq_mul]

/-- The linear equation for multiplication of a relation by a monomial. -/
def momentRow (q : MvPolynomial I ℝ) (a : I →₀ ℕ) (m : (I →₀ ℕ) → ℝ) : ℝ :=
  ∑ b ∈ q.support, q.coeff b * m (a + b)

theorem momentLinear_shift (m : (I →₀ ℕ) → ℝ) (q : MvPolynomial I ℝ) (a : I →₀ ℕ) :
    momentLinear m (monomial a 1 * q) = momentRow q a m := by
  unfold momentRow
  conv_lhs => rw [q.as_sum]
  simp only [Finset.mul_sum, map_sum, monomial_mul_monomial, one_mul, momentLinear_monomial]

theorem momentLinear_multiple (m : (I →₀ ℕ) → ℝ) (p q : MvPolynomial I ℝ)
    (h : ∀ a ∈ p.support, momentRow q a m = 0) : momentLinear m (p * q) = 0 := by
  rw [p.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have he : monomial a (p.coeff a) = (p.coeff a) • monomial a (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, smul_mul_assoc, map_smul, momentLinear_shift, h a ha, smul_zero]

theorem momentLinear_eval (v : I → ℝ) :
    momentLinear (fun a => eval v (monomial a 1)) = (aeval v).toLinearMap := by
  apply (basisMonomials I ℝ).ext
  intro a
  exact momentLinear_unit _ a

end Wormholes

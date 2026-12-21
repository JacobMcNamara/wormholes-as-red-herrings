module
public import Mathlib

/-!
# Moment matrices and positivity of polynomial squares

A positive semidefinite moment matrix controls every polynomial whose
support lies in its finite index set. Evaluation gives such a matrix
as an outer product of monomial values.
-/
public section
open scoped Classical
namespace Wormholes

/-- Positivity of a finite moment matrix implies positivity on polynomial
squares supported by the same set of monomials. -/
theorem nonneg_square_of_moment_matrix {I : Type*}
    (L : MvPolynomial I ℝ →ₗ[ℝ] ℝ) (s : Finset (I →₀ ℕ))
    (h : (Matrix.of (fun a b : ↥s => L (MvPolynomial.monomial (a.val + b.val) 1))).PosSemidef)
    (p : MvPolynomial I ℝ) (hp : p.support ⊆ s) : 0 ≤ L (p*p) := by
  have hexp : p = ∑ a : s, p.coeff a.val • MvPolynomial.monomial a.val 1 := by
    calc
      p = ∑ a ∈ p.support, MvPolynomial.monomial a (p.coeff a) := p.as_sum
      _ = ∑ a ∈ s, MvPolynomial.monomial a (p.coeff a) := by
        apply Finset.sum_subset hp
        intro a _ ha
        simp only [MvPolynomial.notMem_support_iff.mp ha, map_zero]
      _ = _ := by
        rw [Finset.sum_coe_sort s (fun a => p.coeff a • MvPolynomial.monomial a 1)]
        simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have heval : L (p*p) = ∑ a : s, ∑ b : s,
      p.coeff a.val * p.coeff b.val * L (MvPolynomial.monomial (a.val+b.val) 1) := by
    calc
      _ = L ((∑ a : s, p.coeff a.val • MvPolynomial.monomial a.val 1) *
          (∑ a : s, p.coeff a.val • MvPolynomial.monomial a.val 1)) :=
        congrArg (fun q : MvPolynomial I ℝ => L (q*q)) hexp
      _ = _ := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum, smul_mul_smul,
          MvPolynomial.monomial_mul_monomial, mul_one, map_smul, smul_eq_mul]
  rw [heval]
  have hn := h.dotProduct_mulVec_nonneg (fun a : s => p.coeff a.val)
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial,
    Matrix.of_apply, mul_assoc, mul_left_comm, mul_comm] using hn

/-- Evaluation moment matrices are outer products of monomial values. -/
theorem eval_moment_matrix {I : Type*} (v : I → ℝ) (s : Finset (I →₀ ℕ)) :
    (Matrix.of (fun a b : ↥s =>
      MvPolynomial.eval v (MvPolynomial.monomial (a.val + b.val) 1))).PosSemidef := by
  let m : s → ℝ := fun a => MvPolynomial.eval v (MvPolynomial.monomial a.val 1)
  have hm : Matrix.of (fun a b : ↥s =>
      MvPolynomial.eval v (MvPolynomial.monomial (a.val + b.val) 1)) =
      Matrix.vecMulVec m (star m) := by
    ext a b
    change MvPolynomial.eval v (MvPolynomial.monomial (a.val+b.val) 1) = m a * star (m b)
    simp only [star_trivial, m, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hm]
  exact Matrix.posSemidef_vecMulVec_self_star m

end Wormholes

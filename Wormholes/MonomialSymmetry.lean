module

public import Wormholes.LinearMoments

/-!
# Coordinate symmetry on monomial tests

Moving a variable between polynomial arguments can be checked by
moving a single exponent between two multi-indices. No finiteness
assumption on the set of variables is needed.
-/

@[expose] public noncomputable section

namespace Wormholes

open MvPolynomial

variable {σ V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (F : MvPolynomial σ ℝ →ₗ[ℝ] V)

/-- A basis test in each of the two arguments is necessary and sufficient. -/
theorem coordinateSymmetry_iff_monomial :
    CoordinateSymmetry b F ↔ ∀ (i : σ) (a c : σ →₀ ℕ),
      b (F (monomial (a + Finsupp.single i 1) 1)) (F (monomial c 1)) =
        b (F (monomial a 1)) (F (monomial (c + Finsupp.single i 1) 1)) := by
  constructor
  · intro h i a c
    simpa only [monomial_add_single, pow_one] using h i (monomial a 1) (monomial c 1)
  · intro h i p q
    let multiplyThenApply := F.comp (LinearMap.mulRight ℝ (X i))
    have he : b.compl₁₂ multiplyThenApply F = b.compl₁₂ F multiplyThenApply := by
      apply (basisMonomials σ ℝ).ext
      intro a
      apply (basisMonomials σ ℝ).ext
      intro c
      change b (F (monomial a 1 * X i)) (F (monomial c 1)) =
        b (F (monomial a 1)) (F (monomial c 1 * X i))
      simpa only [monomial_add_single, pow_one] using h i a c
    exact DFunLike.congr_fun (DFunLike.congr_fun he p) q

variable (T : (σ →₀ ℕ) → V)

/-- Extend a family of tests on multi-indices linearly to polynomials. -/
def monomialExtension : MvPolynomial σ ℝ →ₗ[ℝ] V :=
  (basisMonomials σ ℝ).constr ℝ T

@[simp] theorem monomialExtension_monomial (a : σ →₀ ℕ) :
    monomialExtension T (monomial a 1) = T a :=
  Module.Basis.constr_basis (basisMonomials σ ℝ) ℝ T a

@[simp] theorem monomialExtension_one : monomialExtension T 1 = T 0 :=
  monomialExtension_monomial T 0

/-- The symmetry test stated directly in terms of the supplied family. -/
theorem coordinateSymmetry_monomialExtension_iff :
    CoordinateSymmetry b (monomialExtension T) ↔ ∀ (i : σ) (a c : σ →₀ ℕ),
      b (T (a + Finsupp.single i 1)) (T c) =
        b (T a) (T (c + Finsupp.single i 1)) := by
  rw [coordinateSymmetry_iff_monomial]
  simp only [monomialExtension_monomial]

end Wormholes

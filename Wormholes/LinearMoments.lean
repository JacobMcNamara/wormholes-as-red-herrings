module

public import Mathlib

/-!
# Positive polynomial moments from symmetric multiplication by coordinates

A linear map of real polynomials into a space with a nonnegative
bilinear form need not be multiplicative. Moving a single coordinate
between the arguments suffices to express the form in terms of moments.
If a relation is orthogonal to every test then its entire ideal vanishes.
-/

@[expose] public noncomputable section

namespace Wormholes

open MvPolynomial

variable {σ V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (F : MvPolynomial σ ℝ →ₗ[ℝ] V)

def CoordinateSymmetry : Prop :=
  ∀ (i : σ) (p q : MvPolynomial σ ℝ),
    b (F (p * X i)) (F q) = b (F p) (F (q * X i))

def momentAtUnit : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  ((b.flip (F 1)).comp F)

theorem coordinate_shift (h : CoordinateSymmetry b F) (r p q : MvPolynomial σ ℝ) :
    b (F (p * r)) (F q) = b (F p) (F (q * r)) := by
  induction r using MvPolynomial.induction_on generalizing p q with
  | C c =>
    have he (x : MvPolynomial σ ℝ) : x * C c = c • x := by
      rw [mul_comm, ← MvPolynomial.smul_eq_C_mul]
    simp only [he, map_smul, LinearMap.smul_apply]
  | add f g hf hg => simp only [mul_add, map_add, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [← mul_assoc, h i, hf, mul_assoc q, mul_comm (X i) f]

theorem momentAtUnit_mul (h : CoordinateSymmetry b F) (p q : MvPolynomial σ ℝ) :
    momentAtUnit b F (p * q) = b (F p) (F q) := by
  change b (F (p * q)) (F 1) = _
  rw [coordinate_shift b F h, one_mul]

theorem exists_positive_moment (g : Set (MvPolynomial σ ℝ))
    (h : CoordinateSymmetry b F) (h1 : b (F 1) (F 1) = 1)
    (hp : ∀ x, 0 ≤ b x x) (hz : ∀ q ∈ g, ∀ y, b (F q) y = 0) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧
      ∀ p, ∀ q ∈ g, L (p * q) = 0 := by
  refine ⟨momentAtUnit b F, h1, ?_, ?_⟩
  · intro p
    rw [momentAtUnit_mul b F h]
    exact hp _
  · intro p q hq
    rw [mul_comm, momentAtUnit_mul b F h]
    exact hz _ hq _

end Wormholes

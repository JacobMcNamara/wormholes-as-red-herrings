module

public import Wormholes.PolynomialOrbit
public import Wormholes.PolynomialTest
public import Wormholes.FormRadical

/-!
# Positive moments from symmetric operators modulo the radical

Let b be a positive semidefinite real symmetric form and v a vector
with b(v,v) = 1. The coordinate operators must commute after pairing
with any vector. To impose q = 0, it suffices to verify q(X)v = 0
modulo a given subspace of the radical. The proof passes to the
quotient and evaluates the moments on the class of v.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {σ V : Type*} [AddCommGroup V] [Module ℝ V]

open FormRadical in
theorem moments_of_operators (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (X : σ → Module.End ℝ V) (v : V) (N : Submodule ℝ V)
    (g : Set (MvPolynomial σ ℝ))
    (hb : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x) (hv : b v v = 1)
    (hn : N ≤ LinearMap.ker b)
    (hs : ∀ i x y, b (X i x) y = b x (X i y))
    (hc : ∀ i j x y, b (X i (X j x)) y = b (X j (X i x)) y)
    (hz : ∀ q ∈ g, PolynomialTest X v N q 0) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧
      ∀ p, ∀ q ∈ g, L (p * q) = 0 := by
  let Y := fun i => FormRadical.map b (X i) (hs i)
  let quotientMap := (LinearMap.ker b).mkQ
  obtain ⟨F,h1,ho⟩ := exists_polynomial_orbit Y (quotientMap v)
    (fun i j => map_commute b (X i) (hs i) (X j) (hs j) (hc i j))
  have hem : N ≤ LinearMap.ker quotientMap := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hn hx)
  have hint (i : σ) (x : V) : quotientMap (X i x) = Y i (quotientMap x) := rfl
  apply exists_positive_moment (form b hb) F g
    (coordinateSymmetry_of_orbit _ Y F ho (fun i => map_symmetric b hb (X i) (hs i)))
    _ (form_nonneg b hb hp)
  · intro q hq y
    rw [(hz q hq).sound quotientMap Y F hem h1 ho hint, map_zero, map_zero, LinearMap.zero_apply]
  · rw [h1]
    exact hv

end Wormholes

module

public import Wormholes.LinearMoments

/-!
# Polynomial tests modulo a null subspace

These rules construct polynomial values by applying operators to a
chosen vector. The value can be changed by a null vector at any stage.
An intertwining map killing the null subspace sends every such test
to the prescribed polynomial orbit.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {σ V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A derivation of a vector representing the value of a polynomial. -/
inductive PolynomialTest (X : σ → Module.End ℝ V) (v : V) (N : Submodule ℝ V) :
    MvPolynomial σ ℝ → V → Prop where
  | one : PolynomialTest X v N 1 v
  | add {p q a b} : PolynomialTest X v N p a → PolynomialTest X v N q b →
      PolynomialTest X v N (p + q) (a + b)
  | smul (r : ℝ) {p a} : PolynomialTest X v N p a → PolynomialTest X v N (r • p) (r • a)
  | mul_X (i : σ) {p a} : PolynomialTest X v N p a →
      PolynomialTest X v N (p * MvPolynomial.X i) (X i a)
  | null {a} : a ∈ N → PolynomialTest X v N 0 a

namespace PolynomialTest

variable {X : σ → Module.End ℝ V} {v : V} {N : Submodule ℝ V}
  {p q : MvPolynomial σ ℝ} {a b : V}

theorem zero : PolynomialTest X v N 0 0 :=
  null N.zero_mem

theorem const (r : ℝ) : PolynomialTest X v N (MvPolynomial.C r) (r • v) := by
  have h := (one (X := X) (v := v) (N := N)).smul r
  rwa [MvPolynomial.smul_eq_C_mul, mul_one] at h

theorem neg (h : PolynomialTest X v N p a) : PolynomialTest X v N (-p) (-a) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : PolynomialTest X v N p a) (h' : PolynomialTest X v N q b) :
    PolynomialTest X v N (p - q) (a - b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℝ) (a : ι → V)
    (h : ∀ i ∈ s, PolynomialTest X v N (p i) (a i)) :
    PolynomialTest X v N (∑ i ∈ s, p i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Replacing the test value by any congruent vector preserves the test. -/
theorem congr (h : PolynomialTest X v N p a) (hba : b - a ∈ N) :
    PolynomialTest X v N p b := by
  simpa only [zero_add, sub_add_cancel] using (null hba).add h

/-- Every derivation yields the correct value in any compatible polynomial orbit. -/
theorem sound {U : Type*} [AddCommGroup U] [Module ℝ U]
    (intertwiner : V →ₗ[ℝ] U) (Y : σ → Module.End ℝ U) (F : MvPolynomial σ ℝ →ₗ[ℝ] U)
    (hG : N ≤ LinearMap.ker intertwiner) (h1 : F 1 = intertwiner v)
    (horbit : ∀ i p, F (p * MvPolynomial.X i) = Y i (F p))
    (hint : ∀ i a, intertwiner (X i a) = Y i (intertwiner a))
    (h : PolynomialTest X v N p a) : F p = intertwiner a := by
  induction h with
  | one => exact h1
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | smul r _ hp => rw [map_smul, map_smul, hp]
  | mul_X i _ hp => rw [horbit, hint, hp]
  | null ha => exact (map_zero F).trans (LinearMap.mem_ker.mp (hG ha)).symm

end PolynomialTest
end Wormholes

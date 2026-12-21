module

public import Wormholes.FirstFactorPermutation

/-!
# Moving a letter between oriented word factors

A leading output letter becomes a leading input letter in the second
word factor. The parity scalar records the two intervening blocks.
The resulting permutation of matrix entries preserves the Hermitian
trace pairing and transports the associated product probes.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Move one output letter to the second input word, including the crossing scalar. -/
def mixedPowerTranspose (e : ℂ) (d a b n m : ℕ)
    (M : Matrix (PowerBasisIndex d (n + 1) × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d b) ℂ) :
    Matrix (PowerBasisIndex d n × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d (b + 1)) ℂ :=
  fun xq yr => e ^ (a + b) * M (Fin.cons (yr.2 0) xq.1, xq.2) (yr.1, Fin.tail yr.2)

@[simp]
theorem mixedPowerTranspose_apply (e : ℂ) (d a b n m : ℕ)
    (M : Matrix (PowerBasisIndex d (n + 1) × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d b) ℂ)
    (x : PowerBasisIndex d n) (q : PowerBasisIndex d a) (y : PowerBasisIndex d m) (i : Fin d) (r : PowerBasisIndex d b) :
    mixedPowerTranspose e d a b n m M (x, q) (y, Fin.cons i r) =
      e ^ (a + b) * M (Fin.cons i x, q) (y, r) := by
  simp [mixedPowerTranspose]

/-- Insert w as the first output factor with coefficient eᵃ. -/
def mixedInsertVector (e : ℂ) (d a n : ℕ) (w : Fin d → ℂ)
    (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) : PowerBasisIndex d (n + 1) × PowerBasisIndex d a → ℂ :=
  fun z => e ^ a * w (z.1 0) * p (Fin.tail z.1, z.2)

@[simp]
theorem mixedInsertVector_apply (e : ℂ) (d a n : ℕ) (w : Fin d → ℂ)
    (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) (i : Fin d) (x : PowerBasisIndex d n) (q : PowerBasisIndex d a) :
    mixedInsertVector e d a n w p (Fin.cons i x, q) = e ^ a * w i * p (x, q) := by
  simp [mixedInsertVector]

/-- Insert the conjugate of w as the first dual input factor with coefficient eᵇ. -/
def mixedInsertDualVector (e : ℂ) (d b m : ℕ) (w : Fin d → ℂ)
    (s : PowerBasisIndex d m × PowerBasisIndex d b → ℂ) : PowerBasisIndex d m × PowerBasisIndex d (b + 1) → ℂ :=
  fun z => e ^ b * star (w (z.2 0)) * s (z.1, Fin.tail z.2)

@[simp]
theorem mixedInsertDualVector_apply (e : ℂ) (d b m : ℕ) (w : Fin d → ℂ)
    (s : PowerBasisIndex d m × PowerBasisIndex d b → ℂ) (y : PowerBasisIndex d m) (i : Fin d) (r : PowerBasisIndex d b) :
    mixedInsertDualVector e d b m w s (y, Fin.cons i r) = e ^ b * star (w i) * s (y, r) := by
  simp [mixedInsertDualVector]

private def mixedPowerEntryEquiv (d a b n m : ℕ) :
    ((PowerBasisIndex d n × PowerBasisIndex d a) × (PowerBasisIndex d m × PowerBasisIndex d (b + 1))) ≃
      ((PowerBasisIndex d (n + 1) × PowerBasisIndex d a) × (PowerBasisIndex d m × PowerBasisIndex d b)) where
  toFun z := ((Fin.cons (z.2.2 0) z.1.1, z.1.2), (z.2.1, Fin.tail z.2.2))
  invFun z := ((Fin.tail z.1.1, z.1.2), (z.2.1, Fin.cons (z.1.1 0) z.2.2))
  left_inv := by rintro ⟨⟨x, q⟩, ⟨y, r⟩⟩; simp
  right_inv := by rintro ⟨⟨x, q⟩, ⟨y, r⟩⟩; simp

private theorem mixedPower_parity_real (e : ℂ) (he : e ^ 2 = 1) : star e = e := by
  rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp

private theorem mixedPower_parity_pow (e : ℂ) (he : e ^ 2 = 1) (k : ℕ) :
    e ^ k * e ^ k = 1 := by
  rw [← mul_pow, ← pow_two, he, one_pow]

/-- Moving an oriented letter preserves the Hermitian trace pairing. -/
theorem mixedPowerTranspose_pairing (e : ℂ) (he : e ^ 2 = 1) (d a b n m : ℕ)
    (M N : Matrix (PowerBasisIndex d (n + 1) × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d b) ℂ) :
    ((mixedPowerTranspose e d a b n m M)ᴴ * mixedPowerTranspose e d a b n m N).trace =
      (Mᴴ * N).trace := by
  rw [Matrix.trace_mul_comm (mixedPowerTranspose e d a b n m M)ᴴ,
    Matrix.trace_mul_comm Mᴴ]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type] using
    (Fintype.sum_equiv (mixedPowerEntryEquiv d a b n m)
      (fun z => mixedPowerTranspose e d a b n m N z.1 z.2 *
        star (mixedPowerTranspose e d a b n m M z.1 z.2))
      (fun z => N z.1 z.2 * star (M z.1 z.2)) (by
        rintro ⟨⟨x, q⟩, ⟨y, r⟩⟩
        change (e ^ (a + b) * N (Fin.cons (r 0) x, q) (y, Fin.tail r)) *
            star (e ^ (a + b) * M (Fin.cons (r 0) x, q) (y, Fin.tail r)) = _
        rw [star_mul, star_pow, mixedPower_parity_real e he]
        calc
          _ = (e ^ (a + b) * e ^ (a + b)) *
              (N (Fin.cons (r 0) x, q) (y, Fin.tail r) *
                star (M (Fin.cons (r 0) x, q) (y, Fin.tail r))) := by ring
          _ = _ := by
            rw [mixedPower_parity_pow e he, one_mul]
            rfl))

/-- The oriented output probe becomes the corresponding conjugated input probe. -/
theorem mixedPowerTranspose_vector (e : ℂ) (he : e ^ 2 = 1) (d a b n m : ℕ)
    (M : Matrix (PowerBasisIndex d (n + 1) × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d b) ℂ)
    (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) (s : PowerBasisIndex d m × PowerBasisIndex d b → ℂ)
    (w : Fin d → ℂ) :
    star (mixedInsertVector e d a n w p) ⬝ᵥ M.mulVec s =
      star p ⬝ᵥ (mixedPowerTranspose e d a b n m M).mulVec (mixedInsertDualVector e d b m w s) := by
  have hc : e ^ (a + b) * e ^ b = e ^ a := by
    rw [pow_add, mul_assoc, mixedPower_parity_pow e he, mul_one]
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Fintype.sum_prod_type] using
    (Fintype.sum_equiv (mixedPowerEntryEquiv d a b n m)
      (fun z => star (p z.1) *
        (mixedPowerTranspose e d a b n m M z.1 z.2 * mixedInsertDualVector e d b m w s z.2))
      (fun z => star (mixedInsertVector e d a n w p z.1) * (M z.1 z.2 * s z.2)) (by
        rintro ⟨⟨x, q⟩, ⟨y, r⟩⟩
        change star (p (x, q)) *
            (e ^ (a + b) * M (Fin.cons (r 0) x, q) (y, Fin.tail r) *
              (e ^ b * star (w (r 0)) * s (y, Fin.tail r))) =
          star (e ^ a * w (r 0) * p (x, q)) *
            (M (Fin.cons (r 0) x, q) (y, Fin.tail r) * s (y, Fin.tail r))
        rw [star_mul, star_mul, star_pow, mixedPower_parity_real e he]
        calc
          _ = (e ^ (a + b) * e ^ b) *
              (star (w (r 0)) * star (p (x, q)) *
                (M (Fin.cons (r 0) x, q) (y, Fin.tail r) * s (y, Fin.tail r))) := by ring
          _ = _ := by rw [hc]; ring)).symm

end Wormholes

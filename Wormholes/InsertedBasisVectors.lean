module

public import Wormholes.MixedPowerTranspose

/-!
# Pairing probes after inserting basis letters
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical

namespace Wormholes

def firstFactorIndex (d a n : ℕ) :
    (Fin d × PowerBasisIndex d n × PowerBasisIndex d a) ≃ (PowerBasisIndex d (n+1) × PowerBasisIndex d a) where
  toFun z := (Fin.cons z.1 z.2.1, z.2.2)
  invFun z := (z.1 0, Fin.tail z.1, z.2)
  left_inv := by rintro ⟨i,x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def dualFactorIndex (d a n : ℕ) :
    (Fin d × PowerBasisIndex d n × PowerBasisIndex d a) ≃ (PowerBasisIndex d n × PowerBasisIndex d (a+1)) where
  toFun z := (z.2.1, Fin.cons z.1 z.2.2)
  invFun z := (z.2 0, z.1, Fin.tail z.2)
  left_inv := by rintro ⟨i,x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

theorem isolate_coordinate {D A B A' B' : Type*}
    [Fintype D] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (u : D × A ≃ A') (v : D × B ≃ B') (i j : D)
    (f : A' → ℂ) (g : B' → ℂ) (p : A → ℂ) (q : B → ℂ)
    (hf : ∀ k x, f (u (k,x)) = if k = i then p x else 0)
    (hg : ∀ k y, g (v (k,y)) = if k = j then q y else 0)
    (M : Matrix A' B' ℂ) :
    star f ⬝ᵥ M.mulVec g =
      star p ⬝ᵥ (M.submatrix (fun x => u (i,x)) (fun y => v (j,y))).mulVec q := by
  unfold dotProduct Matrix.mulVec
  rw [← u.sum_comp]
  simp only [Fintype.sum_prod_type, Pi.star_apply, hf, apply_ite star, star_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg
  unfold dotProduct
  rw [← v.sum_comp]
  simp only [Fintype.sum_prod_type, hg, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply]

theorem mixedInsertVector_pair (e : ℂ) (he : e^2 = 1) (d a b n m : ℕ)
    (i j : Fin d) (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) (q : PowerBasisIndex d m × PowerBasisIndex d b → ℂ)
    (M : Matrix (PowerBasisIndex d (n+1) × PowerBasisIndex d a) (PowerBasisIndex d (m+1) × PowerBasisIndex d b) ℂ) :
    star (mixedInsertVector e d a n (Pi.single i 1) p) ⬝ᵥ
        M.mulVec (mixedInsertVector e d b m (Pi.single j 1) q) =
      e ^ a * e ^ b * (star p ⬝ᵥ
        (M.submatrix (fun x => (Fin.cons i x.1, x.2))
          (fun y => (Fin.cons j y.1, y.2))).mulVec q) := by
  have hr : star e = e := by rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp
  rw [isolate_coordinate (firstFactorIndex d a n) (firstFactorIndex d b m) i j _ _
    ((e^a) • p) ((e^b) • q)]
  · rw [star_smul, star_pow, hr, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  · rintro k ⟨x,y⟩
    by_cases h : k = i <;> simp [firstFactorIndex, h]
  · rintro k ⟨x,y⟩
    by_cases h : k = j <;> simp [firstFactorIndex, h]

theorem mixedInsertDualVector_pair (e : ℂ) (he : e^2 = 1) (d a b n m : ℕ)
    (i j : Fin d) (p : PowerBasisIndex d n × PowerBasisIndex d a → ℂ) (q : PowerBasisIndex d m × PowerBasisIndex d b → ℂ)
    (M : Matrix (PowerBasisIndex d n × PowerBasisIndex d (a+1)) (PowerBasisIndex d m × PowerBasisIndex d (b+1)) ℂ) :
    star (mixedInsertDualVector e d a n (Pi.single i 1) p) ⬝ᵥ
        M.mulVec (mixedInsertDualVector e d b m (Pi.single j 1) q) =
      e ^ a * e ^ b * (star p ⬝ᵥ
        (M.submatrix (fun x => (x.1, Fin.cons i x.2))
          (fun y => (y.1, Fin.cons j y.2))).mulVec q) := by
  have hr : star e = e := by rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp
  rw [isolate_coordinate (dualFactorIndex d a n) (dualFactorIndex d b m) i j _ _
    ((e^a) • p) ((e^b) • q)]
  · rw [star_smul, star_pow, hr, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  · rintro k ⟨x,y⟩
    by_cases h : k = i <;> simp [dualFactorIndex, h]
  · rintro k ⟨x,y⟩
    by_cases h : k = j <;> simp [dualFactorIndex, h]

end Wormholes

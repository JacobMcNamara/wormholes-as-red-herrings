module

public import Wormholes.FirstFactorPermutation

/-!
# Exchanging two prefix blocks

Two prefix blocks exchange positions without changing the remaining
word. The scalar counts one crossing for each pair of letters. Moving
a nonempty block first moves its tail and then its initial letter.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Exchange two consecutive prefix blocks, keeping the remaining word fixed. -/
def blockMove (d a b m : ℕ) : PowerBasisIndex d ((m + b) + a) ≃ PowerBasisIndex d ((m + a) + b) :=
  (wordAppend d a (m + b)).symm.trans
    ((Equiv.prodCongr (Equiv.refl (PowerBasisIndex d a)) (wordAppend d b m).symm).trans
      ((headSwapEquiv (PowerBasisIndex d b) (PowerBasisIndex d a) (PowerBasisIndex d m)).trans
        ((Equiv.prodCongr (Equiv.refl (PowerBasisIndex d b)) (wordAppend d a m)).trans
          (wordAppend d b (m + a)))))

@[simp]
theorem blockMove_apply (d a b m : ℕ)
    (u : PowerBasisIndex d a) (y : PowerBasisIndex d b) (x : PowerBasisIndex d m) :
    blockMove d a b m (wordAppend d a (m + b) (u, wordAppend d b m (y, x))) =
      wordAppend d b (m + a) (y, wordAppend d a m (u, x)) := by
  simp [blockMove, headSwapEquiv]

@[simp]
theorem blockMove_zero (d b m : ℕ) (z : PowerBasisIndex d (m + b)) :
    blockMove d 0 b m z = z := by
  obtain ⟨⟨y, x⟩, rfl⟩ := (wordAppend d b m).surjective z
  simpa only [wordAppend_zero, Nat.add_zero] using
    blockMove_apply d 0 b m default y x

/-- The weighted permutation matrix exchanging two word blocks. -/
def blockSwap (e : ℂ) (d a b m : ℕ) :
    Matrix (PowerBasisIndex d ((m + a) + b)) (PowerBasisIndex d ((m + b) + a)) ℂ :=
  fun z c => if z = blockMove d a b m c then e ^ (a * b) else 0

/-- Each input column is supported at the word with its two prefix blocks exchanged. -/
@[simp]
theorem blockSwap_apply (e : ℂ) (d a b m : ℕ)
    (z : PowerBasisIndex d ((m + a) + b)) (u : PowerBasisIndex d a) (y : PowerBasisIndex d b) (x : PowerBasisIndex d m) :
    blockSwap e d a b m z (wordAppend d a (m + b) (u, wordAppend d b m (y, x))) =
      if z = wordAppend d b (m + a) (y, wordAppend d a m (u, x)) then e ^ (a * b) else 0 := by
  rw [blockSwap, blockMove_apply]

@[simp]
theorem blockSwap_zero (e : ℂ) (d b m : ℕ) : blockSwap e d 0 b m = 1 := by
  ext z c
  simp [blockSwap, Matrix.one_apply]

private theorem matrixPush_blockSwap_apply (e : ℂ) (d a b m : ℕ)
    (z : PowerBasisIndex d (((m + a) + b) + 1)) (i : Fin d)
    (u : PowerBasisIndex d a) (y : PowerBasisIndex d b) (x : PowerBasisIndex d m) :
    matrixPush d ((m + a) + b) ((m + b) + a) (blockSwap e d a b m) z
      (Fin.cons i (wordAppend d a (m + b) (u, wordAppend d b m (y, x)))) =
      if z = Fin.cons i (wordAppend d b (m + a) (y, wordAppend d a m (u, x))) then
        e ^ (a * b) else 0 := by
  obtain ⟨⟨j, z⟩, rfl⟩ := (Fin.consEquiv (n := (m + a) + b) (fun _ => Fin d)).surjective z
  rw [Fin.consEquiv_apply, matrixPush_cons, blockSwap_apply]
  by_cases h : j = i <;> simp [h, Fin.cons_inj]

/-- Move the tail of a nonempty block, then move its first letter across the other block. -/
theorem blockSwap_succ (e : ℂ) (d a b m : ℕ) :
    blockSwap e d (a + 1) b m =
      firstFactorSwap e d b (m + a) *
        matrixPush d ((m + a) + b) ((m + b) + a) (blockSwap e d a b m) := by
  ext z c
  obtain ⟨⟨u, c⟩, rfl⟩ := (wordAppend d (a + 1) (m + b)).surjective c
  obtain ⟨⟨i, u⟩, rfl⟩ := (Fin.consEquiv (n := a) (fun _ => Fin d)).surjective u
  obtain ⟨⟨y, x⟩, rfl⟩ := (wordAppend d b m).surjective c
  simp only [Fin.consEquiv_apply]
  rw [blockSwap_apply]
  simp only [wordAppend_succ]
  rw [Matrix.mul_apply]
  simp only [matrixPush_blockSwap_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, firstFactorSwap_apply]
  rw [Nat.add_mul, one_mul, pow_add, mul_comm (e ^ (a * b)) (e ^ b)]
  simp only [ite_mul, zero_mul]
  rfl

end Wormholes

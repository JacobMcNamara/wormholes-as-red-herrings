module

public import Wormholes.WordAppendLaws
public import Wormholes.WordHeadSwap

/-!
# Moving one letter past a word block

The weighted permutation moves the leading letter past a block of
length `b`, multiplying by `e ^ b`. Its successor law is a graded
first transposition followed by a padded shorter move.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Pad a rectangular word matrix by one unchanged letter. -/
def matrixPush (d m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
    Matrix (PowerBasisIndex d (m + 1)) (PowerBasisIndex d (l + 1)) ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M).submatrix
    (Fin.consEquiv (n := m) (fun _ => Fin d)).symm
    (Fin.consEquiv (n := l) (fun _ => Fin d)).symm

@[simp]
theorem matrixPush_cons (d m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ)
    (i j : Fin d) (x : PowerBasisIndex d m) (y : PowerBasisIndex d l) :
    matrixPush d m l M (Fin.cons i x) (Fin.cons j y) =
      if i = j then M x y else 0 := by
  simp [matrixPush, Matrix.one_apply]

/-- Move the first letter past the following block. -/
def firstFactorPermutation (d b m : ℕ) : PowerBasisIndex d ((m + b) + 1) ≃ PowerBasisIndex d ((m + 1) + b) :=
  (Fin.consEquiv (n := m + b) (fun _ => Fin d)).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin d)) (wordAppend d b m).symm).trans
      ((headSwapEquiv (PowerBasisIndex d b) (Fin d) (PowerBasisIndex d m)).trans
        ((Equiv.prodCongr (Equiv.refl (PowerBasisIndex d b))
          (Fin.consEquiv (n := m) (fun _ => Fin d))).trans
          (wordAppend d b (m + 1)))))

@[simp]
theorem firstFactorPermutation_apply (d b m : ℕ) (i : Fin d) (y : PowerBasisIndex d b) (x : PowerBasisIndex d m) :
    firstFactorPermutation d b m (Fin.cons i (wordAppend d b m (y, x))) =
      wordAppend d b (m + 1) (y, Fin.cons i x) := by
  simp [firstFactorPermutation, headSwapEquiv]

/-- The parity-weighted matrix of the one-letter move. -/
def firstFactorSwap (e : ℂ) (d b m : ℕ) :
    Matrix (PowerBasisIndex d ((m + 1) + b)) (PowerBasisIndex d ((m + b) + 1)) ℂ :=
  fun z c => if z = firstFactorPermutation d b m c then e ^ b else 0

@[simp]
theorem firstFactorSwap_apply (e : ℂ) (d b m : ℕ) (z : PowerBasisIndex d ((m + 1) + b))
    (i : Fin d) (y : PowerBasisIndex d b) (x : PowerBasisIndex d m) :
    firstFactorSwap e d b m z (Fin.cons i (wordAppend d b m (y, x))) =
      if z = wordAppend d b (m + 1) (y, Fin.cons i x) then e ^ b else 0 := by
  simp only [firstFactorSwap, firstFactorPermutation_apply]

/-- Right multiplication by a weighted letter move selects its indicated column. -/
theorem mul_firstFactorSwap (e : ℂ) (d b m : ℕ) {T : Type*}
    (N : Matrix T (PowerBasisIndex d ((m + 1) + b)) ℂ)
    (z : T) (c : PowerBasisIndex d ((m + b) + 1)) :
    (N * firstFactorSwap e d b m) z c = N z (firstFactorPermutation d b m c) * e ^ b := by
  simp [Matrix.mul_apply, firstFactorSwap, mul_ite]

/-- Moving a letter past the empty block is the identity. -/
theorem firstFactorSwap_zero (e : ℂ) (d m : ℕ) : firstFactorSwap e d 0 m = 1 := by
  ext z c
  obtain ⟨⟨i, x⟩, rfl⟩ := (Fin.consEquiv (n := m) (fun _ => Fin d)).surjective c
  have hmove : firstFactorPermutation d 0 m (Fin.cons i x) = Fin.cons i x := by
    simpa only [wordAppend_zero] using firstFactorPermutation_apply d 0 m i default x
  simp only [Fin.consEquiv_apply, firstFactorSwap, hmove, pow_zero, Matrix.one_apply]
  split_ifs <;> simp_all

/-- A first graded transposition exchanges the first two letters of a column. -/
theorem gradedWord_swap_cons (e : ℂ) (he : e ^ 2 = 1) (d n : ℕ)
    (z : PowerBasisIndex d (n + 2)) (i j : Fin d) (x : PowerBasisIndex d n) :
    gradedWord e d (n + 2) (Equiv.swap 0 1) z (Fin.cons i (Fin.cons j x)) =
      if z = Fin.cons j (Fin.cons i x) then e else 0 := by
  obtain ⟨⟨a, b, y⟩, rfl⟩ := (twoCons d n).surjective z
  have h := congrFun (congrFun (gradedWord_headSwap e he d n) (a, b, y)) (i, j, x)
  simpa [matrixHeadSwap, headSwapEquiv, Matrix.one_apply, Fin.cons_inj,
    Prod.mk.injEq, and_comm, and_left_comm] using h

/-- The first graded transposition acts on the columns of an arbitrary matrix. -/
theorem mul_gradedWord_swap_cons (e : ℂ) (he : e ^ 2 = 1) (d n : ℕ) {T : Type*}
    (N : Matrix T (PowerBasisIndex d (n + 2)) ℂ) (z : T)
    (i j : Fin d) (x : PowerBasisIndex d n) :
    (N * gradedWord e d (n + 2) (Equiv.swap 0 1)) z (Fin.cons i (Fin.cons j x)) =
      N z (Fin.cons j (Fin.cons i x)) * e := by
  simp [Matrix.mul_apply, gradedWord_swap_cons e he, mul_ite]

/-- Pass one more letter by first exchanging the two initial letters. -/
theorem firstFactorSwap_succ (e : ℂ) (he : e ^ 2 = 1) (d b m : ℕ) :
    firstFactorSwap e d (b + 1) m =
      matrixPush d ((m + 1) + b) ((m + b) + 1) (firstFactorSwap e d b m) *
        gradedWord e d ((m + b) + 2) (Equiv.swap 0 1) := by
  ext z c
  obtain ⟨⟨k, z⟩, rfl⟩ :=
    (Fin.consEquiv (n := (m + 1) + b) (fun _ => Fin d)).surjective z
  obtain ⟨⟨i, q⟩, rfl⟩ :=
    (Fin.consEquiv (n := m + (b + 1)) (fun _ => Fin d)).surjective c
  obtain ⟨⟨y, x⟩, rfl⟩ := (wordAppend d (b + 1) m).surjective q
  obtain ⟨⟨j, y⟩, rfl⟩ := (Fin.consEquiv (n := b) (fun _ => Fin d)).surjective y
  simp only [Fin.consEquiv_apply]
  rw [firstFactorSwap_apply, wordAppend_succ, wordAppend_succ,
    mul_gradedWord_swap_cons e he, matrixPush_cons, firstFactorSwap_apply]
  by_cases h : k = j <;> simp [Fin.cons_inj, h, pow_succ]

end Wormholes

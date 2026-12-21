module

public import Wormholes.MatrixHeadSwap
public import Wormholes.SignedWords

/-!
# The first adjacent transposition on words

Splitting off the first two letters identifies their transposition with
the matrix exchanging two leading tensor factors. The graded version
has coefficient `e` when `e` is a parity, that is, when `e ^ 2 = 1`.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Split off the first two letters of a word. -/
def twoCons (d n : ℕ) :
    (Fin d × (Fin d × (Fin n → Fin d))) ≃ (Fin (n + 2) → Fin d) :=
  (Equiv.prodCongr (Equiv.refl (Fin d))
    (Fin.consEquiv (n := n) (fun _ => Fin d))).trans
      (Fin.consEquiv (n := n + 1) (fun _ => Fin d))

@[simp]
theorem twoCons_apply (d n : ℕ) (a b : Fin d) (x : Fin n → Fin d) :
    twoCons d n (a, b, x) = Fin.cons a (Fin.cons b x) := rfl

/-- Precomposing a word with the first transposition exchanges its first letters. -/
theorem twoCons_swap (d n : ℕ) (z : Fin d × (Fin d × (Fin n → Fin d))) :
    (twoCons d n z) ∘ Equiv.swap 0 1 =
      twoCons d n (headSwapEquiv (Fin d) (Fin d) (Fin n → Fin d) z) := by
  rcases z with ⟨a, b, x⟩
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k
  · simp [headSwapEquiv]
  · simp [headSwapEquiv]
  · have hzero : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hone : j.succ.succ ≠ (1 : Fin (n + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    simp [headSwapEquiv,
      Equiv.swap_apply_of_ne_of_ne hzero hone]

/-- The ungraded first transposition is a head-swap matrix. -/
theorem wordMatrix_headSwap (d n : ℕ) :
    (wordMatrix d (n + 2) (Equiv.swap 0 1)).submatrix (twoCons d n) (twoCons d n) =
      matrixHeadSwap (Fin d) (Fin d) (Fin n → Fin d) := by
  ext z w
  simp only [Matrix.submatrix_apply, wordMatrix, twoCons_swap,
    (twoCons d n).injective.eq_iff, matrixHeadSwap, Matrix.one_apply, id_eq]
  split_ifs <;> rfl

/-- Without a parity hypothesis the grading chooses between the two signs. -/
theorem gradedWord_headSwap_sign (e : ℂ) (d n : ℕ) :
    (gradedWord e d (n + 2) (Equiv.swap 0 1)).submatrix (twoCons d n) (twoCons d n) =
      (if e = 1 then (1 : ℂ) else -1) •
        matrixHeadSwap (Fin d) (Fin d) (Fin n → Fin d) := by
  have hsign : permSign (Equiv.swap (0 : Fin (n + 2)) 1) = -1 := by
    simpa using permSign_swap_first (0 : Fin (n + 1))
  by_cases h : e = 1
  · simp [gradedWord, h, wordMatrix_headSwap]
  · simp only [gradedWord, ite_eq_right h, hsign, Complex.ofReal_neg, Complex.ofReal_one,
      Matrix.submatrix_smul, Pi.smul_apply, wordMatrix_headSwap]

/-- A parity contributes its scalar to the first adjacent transposition. -/
theorem gradedWord_headSwap (e : ℂ) (he : e ^ 2 = 1) (d n : ℕ) :
    (gradedWord e d (n + 2) (Equiv.swap 0 1)).submatrix (twoCons d n) (twoCons d n) =
      e • matrixHeadSwap (Fin d) (Fin d) (Fin n → Fin d) := by
  rw [gradedWord_headSwap_sign]
  rcases sq_eq_one_iff.mp he with rfl | rfl <;> norm_num

/-- Express the graded transposition back in the original word coordinates. -/
theorem gradedWord_headSwap_back (e : ℂ) (he : e ^ 2 = 1) (d n : ℕ) :
    gradedWord e d (n + 2) (Equiv.swap 0 1) =
      (e • matrixHeadSwap (Fin d) (Fin d) (Fin n → Fin d)).submatrix
        (twoCons d n).symm (twoCons d n).symm := by
  rw [← gradedWord_headSwap e he d n]
  ext x y
  simp

end Wormholes

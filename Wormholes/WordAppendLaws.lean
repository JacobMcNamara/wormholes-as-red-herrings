module

public import Wormholes.WordAppend
public import Wormholes.MatrixDualizeFirstOutput

/-!
# Padding and closing whole word blocks

The recursive word equivalence identifies block padding with repeated
padding by one letter, and block partial trace with repeated partial
trace over the first letter.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- An index (a₁,…,aₙ) for e_{a₁} ⊗ ⋯ ⊗ e_{aₙ} in (ℂᵈ)^⊗n.
In the permutation calculations the tuple is also called a word. -/
abbrev PowerBasisIndex (d n : ℕ) := Fin n → Fin d

/-- Tensor a rectangular word matrix with the identity on a prefix block. -/
def wordPadBlock (d n m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
    Matrix (PowerBasisIndex d (m + n)) (PowerBasisIndex d (l + n)) ℂ :=
  ((1 : Matrix (PowerBasisIndex d n) (PowerBasisIndex d n) ℂ) ⊗ₖ M).submatrix
    (wordAppend d n m).symm (wordAppend d n l).symm

/-- Take the partial trace over a common prefix block. -/
def wordCloseBlock (d n m l : ℕ)
    (M : Matrix (PowerBasisIndex d (m + n)) (PowerBasisIndex d (l + n)) ℂ) :
    Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ :=
  matrixPartialTraceLeft (PowerBasisIndex d l) (PowerBasisIndex d m) (PowerBasisIndex d n)
    (M.submatrix (wordAppend d n m) (wordAppend d n l))

@[simp]
theorem wordPadBlock_append (d n m l : ℕ)
    (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ)
    (u v : PowerBasisIndex d n) (a : PowerBasisIndex d m) (b : PowerBasisIndex d l) :
    wordPadBlock d n m l M (wordAppend d n m (u, a)) (wordAppend d n l (v, b)) =
      if u = v then M a b else 0 := by
  simp [wordPadBlock, Matrix.one_apply]

@[simp]
theorem wordCloseBlock_apply (d n m l : ℕ)
    (M : Matrix (PowerBasisIndex d (m + n)) (PowerBasisIndex d (l + n)) ℂ)
    (a : PowerBasisIndex d m) (b : PowerBasisIndex d l) :
    wordCloseBlock d n m l M a b =
      ∑ u : PowerBasisIndex d n, M (wordAppend d n m (u, a)) (wordAppend d n l (u, b)) := rfl

@[simp]
theorem wordPadBlock_zero (d m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
    wordPadBlock d 0 m l M = M := by
  ext a b
  simp [wordPadBlock]

/-- Padding by a nonempty block first pads by its initial letter. -/
theorem wordPadBlock_succ (d n m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
    wordPadBlock d (n + 1) m l M =
      Matrix.of (fun (a : PowerBasisIndex d (m + (n + 1))) (b : PowerBasisIndex d (l + (n + 1))) =>
        if a 0 = b 0 then
        wordPadBlock d n m l M (Fin.tail a) (Fin.tail b) else 0) := by
  ext a b
  by_cases h : a 0 = b 0 <;>
    simp [wordPadBlock, wordAppend_symm_succ, Matrix.one_apply, Fin.cons_inj, h]

@[simp]
theorem wordCloseBlock_zero (d m l : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
    wordCloseBlock d 0 m l M = M := by
  ext a b
  simp only [wordCloseBlock_apply, Fintype.sum_unique, wordAppend_zero]

/-- Closing a nonempty block first closes its initial letter. -/
theorem wordCloseBlock_succ (d n m l : ℕ)
    (M : Matrix (PowerBasisIndex d (m + (n + 1))) (PowerBasisIndex d (l + (n + 1))) ℂ) :
    wordCloseBlock d (n + 1) m l M =
      wordCloseBlock d n m l
        (Matrix.of (fun a b => ∑ i : Fin d, M (Fin.cons i a) (Fin.cons i b))) := by
  ext a b
  simp only [wordCloseBlock_apply, Matrix.of_apply]
  calc
    _ = ∑ i : Fin d, ∑ u : PowerBasisIndex d n,
        M (Fin.cons i (wordAppend d n m (u, a)))
          (Fin.cons i (wordAppend d n l (u, b))) := by
      symm
      simpa only [Fintype.sum_prod_type, Fin.consEquiv_apply, wordAppend_succ] using
        (Fin.consEquiv (n := n) (fun _ => Fin d)).sum_comp
          (fun u => M (wordAppend d (n + 1) m (u, a))
            (wordAppend d (n + 1) l (u, b)))
    _ = _ := Finset.sum_comm

end Wormholes

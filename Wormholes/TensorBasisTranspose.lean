module

public import Wormholes.WordPadLaws
public import Wormholes.MatrixDualizeRightOutput

/-!
# Moving the initial letter of a word to the input

The first letter of the output becomes a separate input. Composing two
such matrices along their inputs performs the partial trace over that
letter. The two multiplication rules keep track of the remaining indices.
-/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace Wormholes

def dualizeFirstIndex (d n : ℕ) :
    Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin d) ((Fin (n+1) → Fin d) × Fin d) ℂ where
  toFun M x ya := M (Fin.cons ya.2 x) ya.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (d n : ℕ) (A : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
  (M N : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)

@[simp] theorem dualizeFirstIndex_apply (x : Fin n → Fin d) (y : Fin (n+1) → Fin d) (i : Fin d) :
    dualizeFirstIndex d n M x (y, i) = M (Fin.cons i x) y := rfl

theorem dualizeFirstIndex_eq_matrixDualizeRightOutput :
    dualizeFirstIndex d n M = matrixDualizeRightOutput (Fin (n+1) → Fin d) (Fin n → Fin d) (Fin d)
      (M.submatrix (fun xi => Fin.cons xi.2 xi.1) id) := rfl

theorem dualizeFirstIndex_partial :
    dualizeFirstIndex d n M * (dualizeFirstIndex d n N)ᴴ = wordPartial d n (M * Nᴴ) := by
  ext x y
  simp only [wordPartial_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, dualizeFirstIndex_apply]
  exact Finset.sum_comm

theorem dualizeFirstIndex_left :
    A * dualizeFirstIndex d n M = dualizeFirstIndex d n (wordPad d n A * M) := by
  ext x ⟨y, i⟩
  simp only [Matrix.mul_apply, dualizeFirstIndex_apply]
  rw [← (Fin.consEquiv (n := n) (fun _ => Fin d)).sum_comp
    (fun z => wordPad d n A (Fin.cons i x) z * M z y), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, wordPad_cons, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem dualizeFirstIndex_right :
    dualizeFirstIndex d n M * (N ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = dualizeFirstIndex d n (M * N) := by
  ext x ⟨y, i⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, dualizeFirstIndex_apply,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem dualizeFirstIndex_pairing :
    ((dualizeFirstIndex d n M)ᴴ * dualizeFirstIndex d n N).trace = (Mᴴ * N).trace := by
  rw [Matrix.trace_mul_comm, dualizeFirstIndex_partial, wordPartial_trace, Matrix.trace_mul_comm]

end Wormholes

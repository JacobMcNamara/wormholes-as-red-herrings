module

public import Wormholes.MatrixDualizeRightOutput

/-!
# Frobenius reciprocity and partial trace in matrix entries

Regard the first output index as a dual input. Summing over a
common first row and column index takes a partial trace. We
compute the effect on products and on matrix coefficients.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Move the first row index of a matrix to the columns. -/
def matrixDualizeFirstOutput (X A V : Type*) : Matrix (V × A) X ℂ ≃ₗ[ℂ] Matrix A (X × V) ℂ where
  toFun M a xv := M (xv.2, a) xv.1
  invFun N va x := N va.2 (x, va.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matrixDualizeFirstOutput_apply {X A V : Type*} (M : Matrix (V × A) X ℂ)
    (a : A) (x : X) (v : V) : matrixDualizeFirstOutput X A V M a (x, v) = M (v, a) x := rfl

@[simp]
theorem matrixDualizeFirstOutput_symm_apply {X A V : Type*} (N : Matrix A (X × V) ℂ)
    (v : V) (a : A) (x : X) : (matrixDualizeFirstOutput X A V).symm N (v, a) x = N a (x, v) := rfl

/-- Sum over a common leading row and column index. -/
def matrixPartialTraceLeft (X A V : Type*) [Fintype V] :
    Matrix (V × A) (V × X) ℂ →ₗ[ℂ] Matrix A X ℂ where
  toFun M a x := ∑ v, M (v, a) (v, x)
  map_add' M N := by
    ext a x
    change (∑ v, (M (v, a) (v, x) + N (v, a) (v, x))) =
      (∑ v, M (v, a) (v, x)) + ∑ v, N (v, a) (v, x)
    exact Finset.sum_add_distrib
  map_smul' c M := by
    ext a x
    change (∑ v, c * M (v, a) (v, x)) = c * ∑ v, M (v, a) (v, x)
    exact (Finset.mul_sum _ _ _).symm

@[simp]
theorem matrixPartialTraceLeft_apply {X A V : Type*} [Fintype V]
    (M : Matrix (V × A) (V × X) ℂ) (a : A) (x : X) :
    matrixPartialTraceLeft X A V M a x = ∑ v, M (v, a) (v, x) := rfl

/-- Input composition acts on the unchanged input factor after duality. -/
theorem matrixDualizeFirstOutput_pre {X Y A V : Type*} [Fintype X] [Fintype V]
    (M : Matrix (V × A) X ℂ) (N : Matrix X Y ℂ) :
    matrixDualizeFirstOutput X A V M * (N ⊗ₖ (1 : Matrix V V ℂ)) =
      matrixDualizeFirstOutput Y A V (M * N) := by
  ext a ⟨y, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matrixDualizeFirstOutput_apply,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Output composition acts on the unchanged output factor before duality. -/
theorem matrixDualizeFirstOutput_post {X Y A V : Type*} [Fintype A] [Fintype V]
    (M : Matrix (V × A) X ℂ) (N : Matrix Y A ℂ) :
    N * matrixDualizeFirstOutput X A V M =
      matrixDualizeFirstOutput X Y V (((1 : Matrix V V ℂ) ⊗ₖ N) * M) := by
  ext y ⟨x, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matrixDualizeFirstOutput_apply,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Multiplication after duality closes the common leading factor. -/
theorem matrixDualizeFirstOutput_partial {D X A V : Type*} [Fintype D] [Fintype V]
    (M : Matrix (V × A) D ℂ) (N : Matrix (V × X) D ℂ) :
    matrixDualizeFirstOutput D A V M * (matrixDualizeFirstOutput D X V N)ᴴ = matrixPartialTraceLeft X A V (M * Nᴴ) := by
  ext a x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    matrixDualizeFirstOutput_apply, matrixPartialTraceLeft_apply]
  exact Finset.sum_comm

/-- Closing a leading factor preserves the total trace. -/
theorem matrixPartialTraceLeft_trace {A V : Type*} [Fintype A] [Fintype V]
    (M : Matrix (V × A) (V × A) ℂ) : (matrixPartialTraceLeft A A V M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, matrixPartialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Moving the leading row factor preserves the Hermitian trace pairing. -/
theorem matrixDualizeFirstOutput_pairing {X A V : Type*} [Fintype X] [Fintype A] [Fintype V]
    (M N : Matrix (V × A) X ℂ) :
    ((matrixDualizeFirstOutput X A V M)ᴴ * matrixDualizeFirstOutput X A V N).trace = (Mᴴ * N).trace := by
  rw [Matrix.trace_mul_comm, matrixDualizeFirstOutput_partial, matrixPartialTraceLeft_trace, Matrix.trace_mul_comm]

/-- Passing the first output to the dual input conjugates the coordinates of the corresponding vector. -/
theorem matrixDualizeFirstOutput_vector {X A V : Type*} [Fintype X] [Fintype A] [Fintype V]
    (M : Matrix (V × A) X ℂ) (a : A → ℂ) (b : X → ℂ) (v : V → ℂ) :
    star (productVector v a) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (matrixDualizeFirstOutput X A V M).mulVec (productVector b (star v)) := by
  simp only [dotProduct, Matrix.mulVec, productVector, Pi.star_apply,
    star_mul, Fintype.sum_prod_type, matrixDualizeFirstOutput_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro v _
  ring

end Wormholes

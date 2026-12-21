module

public import Mathlib

/-!
# Four phases and positive averages of polynomial evaluations

The four unit phases have vanishing first and second moments. Averaging
four real evaluation maps gives a normalized real linear functional that
is nonnegative on polynomial squares.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- The four unit phases used for cancellation. -/
def phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem phase_unit (i : Fin 4) : star (phase i) * phase i = 1 := by
  fin_cases i <;> norm_num [phase, Complex.star_def]

theorem sum_phase : (∑ i, phase i) = 0 := by
  norm_num [phase, Fin.sum_univ_succ]

theorem sum_phase_sq : (∑ i, phase i * phase i) = 0 := by
  norm_num [phase, Fin.sum_univ_succ]

/-- The real linear average of four polynomial evaluation maps. -/
def averageEval {I : Type*} (v : Fin 4 → I → ℝ) : MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ i, (MvPolynomial.aeval (v i)).toLinearMap

theorem averageEval_apply {I : Type*} (v : Fin 4 → I → ℝ) (p : MvPolynomial I ℝ) :
    averageEval v p = (4 : ℝ)⁻¹ * ∑ i, MvPolynomial.eval (v i) p := by
  simp [averageEval, MvPolynomial.aeval_eq_eval]

theorem averageEval_one {I : Type*} (v : Fin 4 → I → ℝ) : averageEval v 1 = 1 := by
  rw [averageEval_apply]
  norm_num

theorem averageEval_square {I : Type*} (v : Fin 4 → I → ℝ) (p : MvPolynomial I ℝ) :
    0 ≤ averageEval v (p * p) := by
  rw [averageEval_apply]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  rw [map_mul]
  exact mul_self_nonneg _

theorem averageEval_zero {I : Type*} (v : Fin 4 → I → ℝ) (p : MvPolynomial I ℝ)
    (h : (∑ i, MvPolynomial.eval (v i) p) = 0) : averageEval v p = 0 := by
  rw [averageEval_apply, h, mul_zero]

end Wormholes

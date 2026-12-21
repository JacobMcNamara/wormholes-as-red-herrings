module
public import Wormholes.WordPermutations
public import Wormholes.ParityOrbit
public import Wormholes.ComplexOrbitTrace

/-!
# Graded permutation matrices on finite words

The odd case twists permutation matrices by their sign. Their full complex
traces agree with the original, uncorrected action satisfying the parity
orbit identities; the sign correction is undone in the trace comparison.
-/
@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace Wormholes

/-- The ordinary word matrix for even parity, and its sign twist otherwise. -/
def gradedWord (e : ℂ) (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  if e = 1 then wordMatrix d n σ else (permSign σ : ℂ) • wordMatrix d n σ

theorem gradedWord_one (e : ℂ) (d n : ℕ) : gradedWord e d n 1 = 1 := by
  by_cases h : e = 1 <;> simp [gradedWord, h, wordMatrix_one]

theorem gradedWord_mul (e : ℂ) (d n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    gradedWord e d n (σ*τ) = gradedWord e d n σ * gradedWord e d n τ := by
  by_cases h : e = 1
  · simp only [gradedWord, ite_eq_left h, wordMatrix_mul]
  · simp only [gradedWord, ite_eq_right h, permSign_mul, Complex.ofReal_mul,
      wordMatrix_mul, smul_mul_smul]

theorem gradedWord_adjoint (e : ℂ) (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (gradedWord e d n σ)ᴴ = gradedWord e d n σ⁻¹ := by
  by_cases h : e = 1
  · simp only [gradedWord, ite_eq_left h, wordMatrix_adjoint]
  · simp [gradedWord, h, conjTranspose_smul, wordMatrix_adjoint, permSign_inv]

/-- The graded word trace matches the uncorrected parity action's full
complex coefficient at its distinguished vector. -/
theorem gradedWord_trace (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] (d : ℕ) (e : ℂ) (he : e^2 = 1)
    (act : ∀ n : ℕ, Equiv.Perm (Fin n) → (H n ≃ₗᵢ[ℂ] H n))
    (one : ∀ n x, act n 1 x = x)
    (mul : ∀ n σ τ x, act n (σ*τ) x = act n σ (act n τ x))
    (vec : ∀ n, H n) (empty : ‖vec 0‖ = 1)
    (fixed : ∀ n σ,
      inner ℂ (vec (n+1)) (act (n+1) (permTail σ) (vec (n+1))) =
        ((d : ℝ) : ℂ) * inner ℂ (vec n) (act n σ (vec n)))
    (cross : ∀ n (τ σ : Equiv.Perm (Fin (n+1))),
      inner ℂ (act (n+2) (permTail τ) (vec (n+2)))
        (act (n+2) (Equiv.swap 0 1) (act (n+2) (permTail σ) (vec (n+2)))) =
          e * inner ℂ (act (n+1) τ (vec (n+1))) (act (n+1) σ (vec (n+1))))
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (gradedWord e d n σ).trace = inner ℂ (vec n) (act n σ (vec n)) := by
  let O := PermutationOrbit.ofParity H (d : ℝ) e he act one mul vec empty fixed cross
  have ho := O.trace_eq_of_recurrence (fun n σ => (wordMatrix d n σ).trace)
    (wordMatrix_empty d) (fun n p σ => by simpa using wordMatrix_insert d n p σ) n σ
  by_cases heq : e = 1
  · simpa only [gradedWord, ite_eq_left heq, O, PermutationOrbit.ofParity,
      dite_eq_left heq] using ho
  · have hcoef : (wordMatrix d n σ).trace =
        (permSign σ : ℂ) * inner ℂ (vec n) (act n σ (vec n)) := by
      simpa only [O, PermutationOrbit.ofParity, dite_eq_right heq,
        PermutationOrbit.signTwist_apply, inner_smul_right] using ho
    simp only [gradedWord, ite_eq_right heq, trace_smul, smul_eq_mul]
    rw [hcoef]
    have hsign : (permSign σ : ℂ)^2 = 1 := by exact_mod_cast permSign_sq σ
    calc
      _ = (permSign σ : ℂ)^2 * inner ℂ (vec n) (act n σ (vec n)) := by ring
      _ = _ := by rw [hsign, one_mul]

end Wormholes

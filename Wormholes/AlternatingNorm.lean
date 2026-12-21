module

public import Wormholes.PermutationTrace

/-!
# Alternating Gram vectors and integrality

The Gram matrix of the permutations expresses the signed permutation
trace as a squared norm. Dividing the alternating sum by the factorial gives the generalized
binomial coefficient as a squared norm. Positivity for every degree then
forces the real parameter to be a nonnegative integer.

The family of vectors and its Gram identities are hypotheses; no exterior
power or categorical permutation action is constructed here.
-/

@[expose] public noncomputable section

namespace Wormholes

variable (d : ℝ) (T : ∀ n : ℕ, Equiv.Perm (Fin n) → ℝ)
  (h₀ : T 0 1 = 1)
  (hstep : ∀ (n : ℕ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)),
    T (n + 1) (Equiv.Perm.decomposeFin.symm (p, σ)) = (if p = 0 then d else 1) * T n σ)
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  (v : ∀ n : ℕ, Equiv.Perm (Fin n) → H n)
  (hg : ∀ n σ τ, (inner ℂ (v n σ) (v n τ)).re = T n (σ⁻¹ * τ))

include h₀ hstep hg

/-- The unnormalized alternating sum has squared norm equal to factorial
times the falling product. -/
theorem alternating_norm_sq (n : ℕ) :
    ‖∑ σ, permSign σ • v n σ‖ ^ 2 = (n.factorial : ℝ) * fallingProduct d n := by
  classical
  let : InnerProductSpace ℝ (H n) := InnerProductSpace.complexToReal
  have hrow (σ : Equiv.Perm (Fin n)) :
      (∑ τ, permSign σ * permSign τ * T n (σ⁻¹ * τ)) = ∑ τ, permSign τ * T n τ := by
    calc
      _ = ∑ τ, permSign σ * permSign (σ * τ) * T n (σ⁻¹ * (σ * τ)) :=
        (Equiv.sum_comp (Equiv.mulLeft σ)
          (fun τ => permSign σ * permSign τ * T n (σ⁻¹ * τ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [permSign_mul, inv_mul_cancel_left]
        calc
          permSign σ * (permSign σ * permSign τ) * T n τ =
              permSign σ ^ 2 * (permSign τ * T n τ) := by ring
          _ = _ := by rw [permSign_sq, one_mul]
  calc
    ‖∑ σ, permSign σ • v n σ‖ ^ 2 =
        ∑ σ, ∑ τ, permSign σ * permSign τ * T n (σ⁻¹ * τ) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [sum_inner]
      simp only [inner_sum]
      simp only [real_inner_smul_left, real_inner_smul_right]
      simp only [real_inner_eq_re_inner ℂ]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      change permSign τ * (permSign σ * (inner ℂ (v n σ) (v n τ)).re) = _
      rw [hg]
      ring
    _ = (n.factorial : ℝ) * fallingProduct d n := by
      simp only [hrow, signed_sum_trace d T h₀ hstep n, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The factorial-normalized alternating sum has generalized binomial
coefficient as its squared norm. -/
theorem normalized_alternating_norm_sq (n : ℕ) :
    ‖(n.factorial : ℝ)⁻¹ • (∑ σ, permSign σ • v n σ)‖ ^ 2 =
      generalizedBinomial d n := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [norm_smul, mul_pow, alternating_norm_sq d T h₀ hstep v hg n,
    Real.norm_eq_abs, sq_abs, generalizedBinomial]
  field_simp [hn]

/-- Existence of all the prescribed permutation Gram vectors forces
nonnegativity of every falling product. -/
theorem fallingProduct_nonneg_of_permutation_gram (n : ℕ) :
    0 ≤ fallingProduct d n := by
  have hnorm := sq_nonneg ‖∑ σ, permSign σ • v n σ‖
  rw [alternating_norm_sq d T h₀ hstep v hg n] at hnorm
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  nlinarith

/-- The parameter of a family of positive permutation Gram forms is a
nonnegative integer. -/
theorem exists_nat_eq_of_permutation_gram : ∃ m : ℕ, d = (m : ℝ) :=
  exists_nat_eq_of_fallingProduct_nonneg d
    (fallingProduct_nonneg_of_permutation_gram d T h₀ hstep v hg)

end Wormholes

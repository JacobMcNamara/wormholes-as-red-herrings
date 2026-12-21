module

public import Wormholes.MatrixDualizeRightOutput
public import Wormholes.SignedWords

/-!
# Scalar endomorphisms obtained from permutations of tensor factors

Use the tensor product basis after applying Frobenius reciprocity.
A permutation preserves the sum of the indices, so nonzero terms
in the contraction have equal first indices. Relabeling the basis
shows that all diagonal entries agree.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes

def dualizedGradedTensorPower (e : ℂ) (d n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :=
  matrixDualizeRightOutput (Fin (n+1) → Fin d) (Fin d) (Fin n → Fin d)
    ((gradedWord e d (n+1) σ).submatrix (Fin.consEquiv (n := n) (fun _ => Fin d)) id)

/-- Summing the common input word multiplies the original permutation matrices. -/
theorem dualizedGradedTensorPower_mul_apply (e : ℂ) (d n : ℕ) (σ τ : Equiv.Perm (Fin (n+1)))
    (i j : Fin d) :
    (dualizedGradedTensorPower e d n σ * (dualizedGradedTensorPower e d n τ)ᴴ) i j =
      ∑ u : Fin n → Fin d,
        gradedWord e d (n+1) (σ * τ⁻¹) (Fin.cons i u) (Fin.cons j u) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, gradedWord_mul,
    ← gradedWord_adjoint]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_apply]
  rfl

private theorem gradedWord_shared_tail_zero (e : ℂ) {d n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (i j : Fin d) (hij : i ≠ j) (u : Fin n → Fin d) :
    gradedWord e d (n+1) σ (Fin.cons i u) (Fin.cons j u) = 0 := by
  have hne : Fin.cons i u ∘ σ ≠ Fin.cons j u := by
    intro he
    have hsum : i.val + ∑ k, (u k).val = j.val + ∑ k, (u k).val := by
      calc
        _ = ∑ k : Fin (n+1), (Fin.cons (α := fun _ => Fin d) i u k).val := by
          simp [Fin.sum_univ_succ]
        _ = ∑ k : Fin (n+1), ((Fin.cons i u ∘ σ) k).val :=
          (Equiv.sum_comp σ (fun k => (Fin.cons (α := fun _ => Fin d) i u k).val)).symm
        _ = _ := by rw [he]; simp [Fin.sum_univ_succ]
    exact hij (Fin.ext (Nat.add_right_cancel hsum))
  by_cases h : e = 1 <;> simp [gradedWord, wordMatrix, h, hne]

private theorem gradedWord_relabel (e : ℂ) {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin d)) (a b : Fin n → Fin d) :
    gradedWord e d n σ (π ∘ a) (π ∘ b) = gradedWord e d n σ a b := by
  have he : (π ∘ a) ∘ σ = π ∘ b ↔ a ∘ σ = b :=
    π.injective.comp_left.eq_iff
  by_cases h : e = 1 <;> simp [gradedWord, wordMatrix, h, he]

private theorem dualizedGradedTensorPower_diag (e : ℂ) {d n : ℕ} (σ τ : Equiv.Perm (Fin (n+1)))
    (i j : Fin d) :
    (dualizedGradedTensorPower e d n σ * (dualizedGradedTensorPower e d n τ)ᴴ) i i =
      (dualizedGradedTensorPower e d n σ * (dualizedGradedTensorPower e d n τ)ᴴ) j j := by
  rw [dualizedGradedTensorPower_mul_apply, dualizedGradedTensorPower_mul_apply]
  let π := Equiv.swap i j
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) π) _ _ ?_
  intro u
  have hp : π ∘ Fin.cons i u = Fin.cons j (π ∘ u) := by
    rw [Fin.comp_cons, show π i = j from Equiv.swap_apply_left _ _]
  change _ = gradedWord e d (n+1) (σ * τ⁻¹) (Fin.cons j (π ∘ u)) (Fin.cons j (π ∘ u))
  rw [← hp, gradedWord_relabel]

/-- Every contraction is scalar, also for an empty alphabet or an empty tail. -/
theorem dualizedGradedTensorPower_scalar (e : ℂ) (d n : ℕ) (σ τ : Equiv.Perm (Fin (n+1))) :
    ∃ c : ℂ, dualizedGradedTensorPower e d n σ * (dualizedGradedTensorPower e d n τ)ᴴ =
      c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rcases isEmpty_or_nonempty (Fin d) with h | hk
  · exact ⟨0, Matrix.ext fun i => isEmptyElim i⟩
  obtain ⟨k⟩ := hk
  refine ⟨(dualizedGradedTensorPower e d n σ * (dualizedGradedTensorPower e d n τ)ᴴ) k k, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, smul_eq_mul, mul_one]
    exact dualizedGradedTensorPower_diag e σ τ i k
  · rw [ite_eq_right hij, smul_zero, dualizedGradedTensorPower_mul_apply]
    exact Finset.sum_eq_zero fun u _ => gradedWord_shared_tail_zero e _ i j hij u

end Wormholes

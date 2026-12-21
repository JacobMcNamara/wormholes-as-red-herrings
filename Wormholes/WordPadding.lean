module

public import Wormholes.SignedWords

/-!
# Adding an initial letter to a word matrix

Under the head and tail decomposition of a word, padding tensors a
matrix with an identity on the first letter. Extending a permutation
by a fixed first position gives exactly this operation, including its sign.
-/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace Wormholes

/-- Act on the tail while leaving the first letter unchanged. -/
def wordPad (d n : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ →ₗ[ℂ]
    Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ where
  toFun M :=
    let e := Fin.consEquiv (n := n) (fun _ => Fin d)
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M).submatrix e.symm e.symm
  map_add' M N := by
    dsimp only
    rw [Matrix.kronecker_add]
    rfl
  map_smul' c M := by
    dsimp only
    rw [Matrix.kronecker_smul]
    rfl

theorem wordPad_kronecker (d n : ℕ) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (wordPad d n M).submatrix (Fin.consEquiv (n := n) (fun _ => Fin d))
      (Fin.consEquiv (n := n) (fun _ => Fin d)) = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin d)
  ext a b
  change ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M) (e.symm (e a)) (e.symm (e b)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

@[simp] theorem wordPad_cons (d n : ℕ) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (i j : Fin d) (x y : Fin n → Fin d) :
    wordPad d n M (Fin.cons i x) (Fin.cons j y) = if i = j then M x y else 0 := by
  have h := congrArg (fun N => N (i, x) (j, y)) (wordPad_kronecker d n M)
  rw [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul] at h
  exact h

theorem wordMatrix_tail (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    wordMatrix d (n+1) (permTail σ) = wordPad d n (wordMatrix d n σ) := by
  ext a b
  let e := Fin.consEquiv (n := n) (fun _ => Fin d)
  obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective b
  have he : Fin.cons i x ∘ permTail σ = Fin.cons j y ↔ i = j ∧ x ∘ σ = y := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h 0, ?_⟩
      funext k
      simpa using congrFun h k.succ
    · rintro ⟨rfl, rfl⟩
      funext k
      exact Fin.cases (by simp) (fun l => by simp) k
  change wordMatrix d (n+1) (permTail σ) (Fin.cons i x) (Fin.cons j y) =
    wordPad d n (wordMatrix d n σ) (Fin.cons i x) (Fin.cons j y)
  rw [wordPad_cons]
  simp only [wordMatrix, he]
  by_cases hij : i = j <;> simp [hij]

theorem gradedWord_tail (e : ℂ) (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    gradedWord e d (n+1) (permTail σ) = wordPad d n (gradedWord e d n σ) := by
  by_cases h : e = 1 <;> simp [gradedWord, h, wordMatrix_tail, permSign_tail]

end Wormholes

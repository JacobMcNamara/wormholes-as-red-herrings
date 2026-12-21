module
public import Wormholes.SignedWords

/-!
# Partial trace of permutation matrices on words

Tracing the common first letter removes an inserted fixed point with a factor
of the alphabet size, or removes a nontrivial insertion with its parity sign.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace Wormholes

/-- Partial trace over the first letter of a finite word. -/
def wordPartial (d n : ℕ) :
    Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ where
  toFun M x y := ∑ a : Fin d, M (Fin.cons a x) (Fin.cons a y)
  map_add' M N := by
    funext x y
    change (∑ a : Fin d, (M (Fin.cons a x) (Fin.cons a y) +
      N (Fin.cons a x) (Fin.cons a y))) =
      (∑ a : Fin d, M (Fin.cons a x) (Fin.cons a y)) +
      ∑ a : Fin d, N (Fin.cons a x) (Fin.cons a y)
    exact Finset.sum_add_distrib
  map_smul' c M := by
    funext x y
    change (∑ a : Fin d, c * M (Fin.cons a x) (Fin.cons a y)) =
      c * ∑ a : Fin d, M (Fin.cons a x) (Fin.cons a y)
    exact (Finset.mul_sum _ _ _).symm

@[simp] theorem wordPartial_apply (d n : ℕ)
    (M : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (x y : Fin n → Fin d) :
    wordPartial d n M x y = ∑ a : Fin d, M (Fin.cons a x) (Fin.cons a y) := rfl

private theorem word_swap' {α : Type*} {n : ℕ}
    (x : Fin (n+1) → α) (p : Fin n) (h : x 0 = x p.succ)
    (i : Fin (n+1)) : x (Equiv.swap 0 p.succ i) = x i := by
  by_cases hi : i = 0
  · subst i
    simpa using h.symm
  by_cases hp : i = p.succ
  · subst i
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hp]

theorem word_insert_iff {α : Type*} {n : ℕ}
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (a : α) (x y : Fin n → α) :
    (Fin.cons a x) ∘ Equiv.Perm.decomposeFin.symm (p.succ, σ) = Fin.cons a y ↔
      a = x p ∧ x ∘ σ = y := by
  constructor
  · intro h
    have hhead : a = x p := by
      simpa using (congrFun h 0).symm
    refine ⟨hhead, ?_⟩
    have hs : (Fin.cons a x : Fin (n+1) → α) 0 =
        (Fin.cons a x : Fin (n+1) → α) p.succ := by simpa using hhead
    funext i
    have hi := congrFun h i.succ
    simpa only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
      word_swap' (Fin.cons a x) p hs, Fin.cons_succ] using hi
  · rintro ⟨hhead, htail⟩
    have hs : (Fin.cons a x : Fin (n+1) → α) 0 =
        (Fin.cons a x : Fin (n+1) → α) p.succ := by simpa using hhead
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hhead.symm
    · change (Fin.cons a x : Fin (n+1) → α)
          (Equiv.Perm.decomposeFin.symm (p.succ, σ) j.succ) =
        (Fin.cons a y : Fin (n+1) → α) j.succ
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, word_swap' (Fin.cons a x) p hs]
      exact congrFun htail j

theorem word_tail_iff {α : Type*} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : α) (x y : Fin n → α) :
    (Fin.cons a x) ∘ Equiv.Perm.decomposeFin.symm (0, σ) = Fin.cons a y ↔
      x ∘ σ = y := by
  constructor
  · intro h
    funext i
    simpa using congrFun h i.succ
  · intro h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using congrFun h j

/-- Partial trace removes the newly inserted position from the word action. -/
theorem wordPartial_wordMatrix (d n : ℕ) (p : Fin (n+1))
    (σ : Equiv.Perm (Fin n)) :
    wordPartial d n (wordMatrix d (n+1) (Equiv.Perm.decomposeFin.symm (p,σ))) =
      (if p = 0 then (d : ℂ) else 1) • wordMatrix d n σ := by
  refine Fin.cases ?_ (fun q => ?_) p
  · funext x y
    simp only [wordPartial_apply, wordMatrix, word_tail_iff, ite_true,
      Matrix.smul_apply, smul_eq_mul]
    simp
  · funext x y
    simp only [wordPartial_apply, wordMatrix, word_insert_iff, Fin.succ_ne_zero,
      ite_false, one_smul]
    by_cases hxy : x ∘ σ = y <;> simp [hxy]

/-- A graded insertion contributes the alphabet size if fixed, and its parity
otherwise, when its first letter is traced out. -/
theorem gradedWord_partial (e : ℂ) (he : e^2 = 1) (d n : ℕ)
    (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    wordPartial d n (gradedWord e d (n+1) (Equiv.Perm.decomposeFin.symm (p,σ))) =
      (if p = 0 then (d : ℂ) else e) • gradedWord e d n σ := by
  by_cases heq : e = 1
  · subst e
    simpa only [gradedWord, ite_true] using wordPartial_wordMatrix d n p σ
  · have heq' : e = -1 := (sq_eq_one_iff.mp he).resolve_left heq
    subst e
    by_cases hp : p = 0 <;>
      simp [gradedWord, heq, wordPartial_wordMatrix, permSign_decomposeFin, hp]
    exact smul_comm _ _ _

end Wormholes

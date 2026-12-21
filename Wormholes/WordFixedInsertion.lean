module

public import Wormholes.PermutationInsertion

/-!
# Fixed words under permutation insertion

Adding a fixed first position gives one freely chosen letter. Inserting the
first position into an existing cycle forces its letter to equal the letter
at the insertion position. These explicit equivalences give the fixed-word
counting recurrence.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

/-- Words unchanged by permuting their positions. -/
abbrev FixedWords (α : Type*) {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  {x : Fin n → α // x ∘ σ = x}

theorem fixedWord_permTail_iff {α : Type*} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → α) :
    x ∘ permTail σ = x ↔ Fin.tail x ∘ σ = Fin.tail x := by
  constructor
  · intro h
    funext i
    change x ((σ i).succ) = x i.succ
    simpa using congrFun h i.succ
  · intro h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa [Fin.tail] using congrFun h j

private theorem word_swap {α : Type*} {n : ℕ}
    (x : Fin (n + 1) → α) (p : Fin n) (h : x 0 = x p.succ)
    (i : Fin (n + 1)) : x (Equiv.swap 0 p.succ i) = x i := by
  by_cases hi : i = 0
  · subst i
    simpa using h.symm
  by_cases hp : i = p.succ
  · subst i
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hp]

/-- In a nonzero insertion the new letter is forced, and the tail is
fixed by the original permutation. -/
theorem fixedWord_insert_iff {α : Type*} {n : ℕ}
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → α) :
    x ∘ Equiv.Perm.decomposeFin.symm (p.succ, σ) = x ↔
      x 0 = x p.succ ∧ Fin.tail x ∘ σ = Fin.tail x := by
  constructor
  · intro h
    have hhead : x 0 = x p.succ := by simpa using (congrFun h 0).symm
    refine ⟨hhead, ?_⟩
    funext i
    change x ((σ i).succ) = x i.succ
    have hi := congrFun h i.succ
    simpa only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
      word_swap x p hhead] using hi
  · rintro ⟨hhead, htail⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hhead.symm
    · change x (Equiv.Perm.decomposeFin.symm (p.succ, σ) j.succ) = x j.succ
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, word_swap x p hhead]
      exact congrFun htail j

/-- A newly fixed position carries one arbitrary letter. -/
def fixedWordsTailEquiv (α : Type*) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FixedWords α (permTail σ) ≃ α × FixedWords α σ where
  toFun x := ⟨x.val 0, ⟨Fin.tail x.val, (fixedWord_permTail_iff σ x.val).mp x.property⟩⟩
  invFun x := ⟨Fin.cons x.1 x.2.val, (fixedWord_permTail_iff σ _).mpr (by
    simpa using x.2.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact Fin.cons_self_tail x.val
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change Fin.tail (Fin.cons x.1 x.2.val : Fin (n + 1) → α) = x.2.val
      simp

/-- Inserting the new position into an old cycle leaves the fixed-word
set in bijection with the original fixed-word set. -/
def fixedWordsInsertEquiv (α : Type*) {n : ℕ} (p : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    FixedWords α (Equiv.Perm.decomposeFin.symm (p.succ, σ)) ≃ FixedWords α σ where
  toFun x := ⟨Fin.tail x.val, ((fixedWord_insert_iff p σ x.val).mp x.property).2⟩
  invFun x := ⟨Fin.cons (x.val p) x.val, (fixedWord_insert_iff p σ _).mpr (by
    constructor
    · simp
    · simpa using x.property)⟩
  left_inv x := by
    apply Subtype.ext
    have hh := ((fixedWord_insert_iff p σ x.val).mp x.property).1
    change Fin.cons (x.val p.succ) (Fin.tail x.val) = x.val
    rw [← hh, Fin.cons_self_tail]
  right_inv x := by
    apply Subtype.ext
    change Fin.tail (Fin.cons (x.val p) x.val : Fin (n + 1) → α) = x.val
    simp

/-- The cardinality recurrence for fixed words under permutation insertion. -/
theorem fixedWord_card_decomposeFin (d : ℕ) {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    Fintype.card (FixedWords (Fin d) (Equiv.Perm.decomposeFin.symm (p, σ))) =
      (if p = 0 then d else 1) * Fintype.card (FixedWords (Fin d) σ) := by
  refine Fin.cases ?_ (fun q => ?_) p
  · change Fintype.card (FixedWords (Fin d) (permTail σ)) =
      d * Fintype.card (FixedWords (Fin d) σ)
    simpa only [Fintype.card_prod, Fintype.card_fin]
      using Fintype.card_congr (fixedWordsTailEquiv (Fin d) σ)
  · simpa only [Fin.succ_ne_zero, ite_false, one_mul]
      using Fintype.card_congr (fixedWordsInsertEquiv (Fin d) q σ)

/-- The fixed-word indicator sum is the cardinality of the fixed-word subtype. -/
theorem fixedWord_sum_eq_card (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ x : Fin n → Fin d, if x ∘ σ = x then (1 : ℂ) else 0) =
      (Fintype.card (FixedWords (Fin d) σ) : ℂ) := by
  rw [Fintype.card_subtype]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The complex indicator-sum form of the insertion recurrence. -/
theorem fixedWord_sum_decomposeFin (d : ℕ) {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (∑ x : Fin (n + 1) → Fin d,
      if x ∘ Equiv.Perm.decomposeFin.symm (p, σ) = x then (1 : ℂ) else 0) =
      (if p = 0 then (d : ℂ) else 1) *
        ∑ x : Fin n → Fin d, if x ∘ σ = x then (1 : ℂ) else 0 := by
  rw [fixedWord_sum_eq_card, fixedWord_sum_eq_card, fixedWord_card_decomposeFin]
  split_ifs <;> simp

end Wormholes

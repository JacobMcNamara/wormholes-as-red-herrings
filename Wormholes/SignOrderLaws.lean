module

public import Wormholes.SignOrder

/-!
# Functorial laws for ordered signs
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.Order

variable {α β γ δ : Type*}

/-- Characters multiply under composition, even between different types. -/
theorem char_trans (a : Order α) (b : Order β) (c : Order γ)
    (e : α ≃ β) (f : β ≃ γ) :
    a.char c (e.trans f) = a.char b e * b.char c f := by
  rcases a with ⟨n, A⟩
  rcases b with ⟨m, B⟩
  rcases c with ⟨k, C⟩
  have hnm : n = m := size_eq ⟨n,A⟩ ⟨m,B⟩ e
  have hmk : m = k := size_eq ⟨m,B⟩ ⟨k,C⟩ f
  subst m
  subst k
  change Equiv.Perm.sign ((A.symm.trans (e.trans f)).trans C) =
    Equiv.Perm.sign ((A.symm.trans e).trans B) *
      Equiv.Perm.sign ((B.symm.trans f).trans C)
  have he : ((A.symm.trans (e.trans f)).trans C) =
      ((A.symm.trans e).trans B).trans ((B.symm.trans f).trans C) := by
    apply Equiv.ext
    intro i
    simp
  rw [he, Equiv.Perm.sign_trans, mul_comm]

/-- Reversing an equivalence preserves its sign. -/
theorem char_symm (a : Order α) (b : Order β) (e : α ≃ β) :
    b.char a e.symm = a.char b e := by
  have h := char_trans a b a e e.symm
  rw [Equiv.self_trans_symm, char_refl] at h
  calc
    b.char a e.symm = a.char b e * (a.char b e * b.char a e.symm) := by
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = a.char b e := by rw [← h, mul_one]

/-- Disjoint sums multiply the two relative signs. -/
theorem char_sumCongr (a : Order α) (b : Order β) (c : Order γ) (d : Order δ)
    (e : α ≃ β) (f : γ ≃ δ) :
    (a.sum c).char (b.sum d) (Equiv.sumCongr e f) = a.char b e * c.char d f := by
  rcases a with ⟨n, A⟩
  rcases b with ⟨m, B⟩
  rcases c with ⟨k, C⟩
  rcases d with ⟨l, D⟩
  have hnm : n = m := size_eq ⟨n,A⟩ ⟨m,B⟩ e
  have hkl : k = l := size_eq ⟨k,C⟩ ⟨l,D⟩ f
  subst m
  subst l
  let p : Equiv.Perm (Fin n) := (A.symm.trans e).trans B
  let q : Equiv.Perm (Fin k) := (C.symm.trans f).trans D
  have he : (sum (⟨n,A⟩ : Order α) ⟨k,C⟩).enumPerm
      (sum (⟨n,B⟩ : Order β) ⟨k,D⟩) (Equiv.sumCongr e f) =
      finSumFinEquiv.permCongr (Equiv.sumCongr p q) := by
    apply Equiv.ext
    intro i
    change finSumFinEquiv
      (Sum.map B D (Sum.map e f (Sum.map A.symm C.symm (finSumFinEquiv.symm i)))) =
        finSumFinEquiv (Sum.map p q (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i <;> rfl
  change Equiv.Perm.sign ((sum (⟨n,A⟩ : Order α) ⟨k,C⟩).enumPerm
      (sum (⟨n,B⟩ : Order β) ⟨k,D⟩) (Equiv.sumCongr e f)) =
    Equiv.Perm.sign p * Equiv.Perm.sign q
  rw [he]
  erw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Reparenthesizing a concatenated enumeration preserves its positions. -/
theorem char_sumAssoc (a : Order α) (b : Order β) (c : Order γ) :
    ((a.sum b).sum c).char (a.sum (b.sum c)) (Equiv.sumAssoc α β γ) = 1 := by
  apply char_of_positions
  rintro ((x | x) | x)
  · rfl
  · rfl
  · change a.pointCount + (b.pointCount + (c.enum x : ℕ)) = (a.pointCount + b.pointCount) + (c.enum x : ℕ)
    exact (Nat.add_assoc _ _ _).symm

/-- Removing the empty left summand has positive sign. -/
theorem char_unitor_left (a : Order α) :
    (empty.sum a).char a (Equiv.emptySum Empty α) = 1 := by
  apply char_of_positions
  rintro (x | x)
  · exact x.elim
  · change (a.enum x : ℕ) = 0 + (a.enum x : ℕ)
    exact (Nat.zero_add _).symm

/-- Removing the empty right summand has positive sign. -/
theorem char_unitor_right (a : Order α) :
    (a.sum empty).char a (Equiv.sumEmpty α Empty) = 1 := by
  apply char_of_positions
  rintro (x | x)
  · rfl
  · exact x.elim

/-- Inserting the empty left summand also has positive sign. -/
theorem char_unitor_left_symm (a : Order α) :
    a.char (empty.sum a) (Equiv.emptySum Empty α).symm = 1 := by
  rw [char_symm, char_unitor_left]

/-- Inserting the empty right summand also has positive sign. -/
theorem char_unitor_right_symm (a : Order α) :
    a.char (a.sum empty) (Equiv.sumEmpty α Empty).symm = 1 := by
  rw [char_symm, char_unitor_right]

end Wormholes.SignModel.Order

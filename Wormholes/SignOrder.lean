module

public import Mathlib

/-!
# Signs relative to finite enumerations

An order is a finite enumeration. Its character compares enumerations on
possibly different types, using the canonical identification of equally
sized finite ordinals.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

/-- A finite ordered type, presented without a pre-existing finite instance. -/
structure Order (α : Type*) where
  pointCount : ℕ
  enum : α ≃ Fin pointCount

namespace Order
variable {α β γ δ : Type*}

/-- Concatenation of the two enumerations. -/
def sum (a : Order α) (b : Order β) : Order (α ⊕ β) where
  pointCount := a.pointCount + b.pointCount
  enum := (Equiv.sumCongr a.enum b.enum).trans finSumFinEquiv

/-- The canonical empty enumeration. -/
def empty : Order Empty where
  pointCount := 0
  enum := Equiv.equivOfIsEmpty _ _

/-- Equivalent ordered types have the same number of elements. -/
theorem size_eq (a : Order α) (b : Order β) (e : α ≃ β) : a.pointCount = b.pointCount := by
  simpa using Fintype.card_congr ((a.enum.symm.trans e).trans b.enum)

/-- The permutation of the source ordinal determined by an equivalence. -/
def enumPerm (a : Order α) (b : Order β) (e : α ≃ β) : Equiv.Perm (Fin a.pointCount) :=
  ((a.enum.symm.trans e).trans b.enum).trans (finCongr (a.size_eq b e).symm)

/-- The sign of an equivalence relative to the two specified enumerations. -/
def char (a : Order α) (b : Order β) (e : α ≃ β) : ℤˣ :=
  Equiv.Perm.sign (a.enumPerm b e)

@[simp] theorem enumPerm_val (a : Order α) (b : Order β) (e : α ≃ β) (i : Fin a.pointCount) :
    (a.enumPerm b e i : ℕ) = (b.enum (e (a.enum.symm i)) : ℕ) := rfl

/-- An equivalence preserving ordinal positions has positive sign. -/
theorem char_of_positions (a : Order α) (b : Order β) (e : α ≃ β)
    (h : ∀ x, (b.enum (e x) : ℕ) = (a.enum x : ℕ)) : a.char b e = 1 := by
  have he : a.enumPerm b e = 1 := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    simpa only [enumPerm_val, Equiv.apply_symm_apply, Equiv.Perm.one_apply] using
      h (a.enum.symm i)
  rw [char, he, map_one]

@[simp] theorem char_refl (a : Order α) : a.char a (Equiv.refl α) = 1 :=
  a.char_of_positions a _ (fun _ => rfl)

end Order
end Wormholes.SignModel

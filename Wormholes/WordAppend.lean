module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Prefixing a whole block of letters

The prefix length is the recursion parameter. Splitting one letter
from the prefix agrees with splitting one letter from the resulting
word, with no casts in the successor formulas.
-/

@[expose] public section

namespace Wormholes

/-- Concatenate a prefix of length `n` and a word of length `m`. -/
def wordAppend (d : ℕ) : (n m : ℕ) →
    ((Fin n → Fin d) × (Fin m → Fin d)) ≃ (Fin (m + n) → Fin d)
  | 0, m => Equiv.uniqueProd (Fin m → Fin d) (Fin 0 → Fin d)
  | n + 1, m =>
    (Equiv.prodCongr (Fin.consEquiv (n := n) (fun _ => Fin d)).symm
      (Equiv.refl (Fin m → Fin d))).trans
      ((Equiv.prodAssoc (Fin d) (Fin n → Fin d) (Fin m → Fin d)).trans
        ((Equiv.prodCongr (Equiv.refl (Fin d)) (wordAppend d n m)).trans
          (Fin.consEquiv (n := m + n) (fun _ => Fin d))))

/-- The empty prefix gives the usual elimination of a unique product factor. -/
theorem wordAppend_zero_equiv (d m : ℕ) :
    wordAppend d 0 m = Equiv.uniqueProd (Fin m → Fin d) (Fin 0 → Fin d) := rfl

@[simp]
theorem wordAppend_zero (d m : ℕ) (y : Fin 0 → Fin d) (x : Fin m → Fin d) :
    wordAppend d 0 m (y, x) = x := rfl

@[simp]
theorem wordAppend_succ (d n m : ℕ) (a : Fin d)
    (y : Fin n → Fin d) (x : Fin m → Fin d) :
    wordAppend d (n + 1) m (Fin.cons a y, x) =
      Fin.cons a (wordAppend d n m (y, x)) := by
  simp [wordAppend]

@[simp]
theorem wordAppend_symm_zero (d m : ℕ) (x : Fin m → Fin d) :
    (wordAppend d 0 m).symm x = (default, x) := rfl

@[simp]
theorem wordAppend_symm_cons (d n m : ℕ) (a : Fin d)
    (z : Fin (m + n) → Fin d) :
    (wordAppend d (n + 1) m).symm (Fin.cons a z) =
      (Fin.cons a ((wordAppend d n m).symm z).1, ((wordAppend d n m).symm z).2) := by
  simp [wordAppend]

/-- Split an arbitrary nonempty word by first removing its head. -/
theorem wordAppend_symm_succ (d n m : ℕ) (z : Fin (m + (n + 1)) → Fin d) :
    (wordAppend d (n + 1) m).symm z =
      (Fin.cons (z 0) ((wordAppend d n m).symm (Fin.tail z)).1,
        ((wordAppend d n m).symm (Fin.tail z)).2) := by
  simpa only [Fin.cons_self_tail] using wordAppend_symm_cons d n m (z 0) (Fin.tail z)

end Wormholes

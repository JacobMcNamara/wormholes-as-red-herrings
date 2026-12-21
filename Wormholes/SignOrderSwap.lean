module

public import Wormholes.SignOrder

/-!
# The sign of exchanging two ordered blocks

Every element in the first block crosses every element in the second.
Thus ordinary sum exchange has sign minus one to the product of the
block sizes, including when either block is empty.
-/

@[expose] public noncomputable section
open scoped Classical
set_option backward.defeqAttrib.useBackward true

namespace Wormholes.SignModel.Order

/-- The ordinal permutation exchanging two consecutive blocks. -/
def sumCommPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n))).trans finSumFinEquiv).trans
    (finCongr (Nat.add_comm n m))

/-- The sign of the canonical ordinal block exchange. -/
theorem sign_sumCommPerm (m n : ℕ) :
    Equiv.Perm.sign (sumCommPerm m n) = (-1 : ℤˣ) ^ (m * n) := by
  unfold sumCommPerm
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  dsimp
  simp only [Fin.cast_lt_cast]
  simp_rw [← finSumFinEquiv.prod_comp, ← Finset.prod_map_equiv finSumFinEquiv.symm]
  simp only [Equiv.symm_apply_apply, ← Fin.val_fin_lt, Equiv.symm_symm, Function.comp_apply,
    ← Finset.prod_ite_mem_eq (Finset.map _ _), Finset.mem_map_equiv, Finset.mem_Ioi,
    Fintype.prod_sum_type, finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.swap_inl,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.swap_inr, add_lt_add_iff_left,
    ← ite_not (α := ℤˣ) (p := _ < _) (y := 1), ← ite_and, and_not_self]
  simp [(Fin.isLt _).trans_le, (Fin.isLt _).le.trans, pow_mul]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

variable {α β : Type*}

/-- Enumerating an ordinary sum exchange gives the ordinal block exchange. -/
theorem enumPerm_sumComm (a : Order α) (b : Order β) :
    (a.sum b).enumPerm (b.sum a) (Equiv.sumComm α β) = sumCommPerm a.pointCount b.pointCount := by
  change ((((finSumFinEquiv.symm.trans (Equiv.sumCongr a.enum.symm b.enum.symm)).trans
    (Equiv.sumComm α β)).trans ((Equiv.sumCongr b.enum a.enum).trans finSumFinEquiv)).trans
      (finCongr (Nat.add_comm b.pointCount a.pointCount))) = sumCommPerm a.pointCount b.pointCount
  apply Equiv.ext
  intro i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> apply Fin.ext <;> simp [sumCommPerm]

/-- Ordinary heterogeneous sum exchange contributes one minus sign per crossing pair. -/
theorem char_sumComm (a : Order α) (b : Order β) :
    (a.sum b).char (b.sum a) (Equiv.sumComm α β) = (-1 : ℤˣ) ^ (a.pointCount * b.pointCount) := by
  have h := congrArg Equiv.Perm.sign (enumPerm_sumComm a b)
  exact h.trans (sign_sumCommPerm a.pointCount b.pointCount)

end Wormholes.SignModel.Order

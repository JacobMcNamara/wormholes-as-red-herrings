module

public import Wormholes.PermutationTrace

/-!
# Inserting a strand by an adjacent transposition

The tail embedding fixes the new first position and shifts a permutation
to the remaining positions. Conjugating the first adjacent transposition
by a tail transposition realizes insertion at any prescribed position.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- Extend a permutation by fixing a new first position. -/
def permTail {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

@[simp]
theorem permTail_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permTail σ 0 = 0 := by
  simp [permTail]

@[simp]
theorem permTail_apply_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permTail σ i.succ = (σ i).succ := by
  simp [permTail]

@[simp]
theorem permTail_one (n : ℕ) : permTail (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem permTail_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permTail (σ * τ) = permTail σ * permTail τ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Equiv.Perm.mul_apply]

@[simp]
theorem permTail_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permTail σ⁻¹ = (permTail σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permTail_mul, inv_mul_cancel, permTail_one]

@[simp]
theorem permSign_tail {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permSign (permTail σ) = permSign σ := by
  simp [permTail, permSign_decomposeFin]

/-- Exchanging the first position with any tail position has negative sign. -/
theorem permSign_swap_first {n : ℕ} (p : Fin n) :
    permSign (Equiv.swap (0 : Fin (n + 1)) p.succ) = -1 := by
  simp [permSign, Equiv.Perm.sign_swap (Fin.succ_ne_zero p).symm]

/-- The insertion decomposition is a first-position swap followed by the
tail embedding. -/
theorem decomposeFin_eq_swap_mul_tail {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, σ) = Equiv.swap 0 p * permTail σ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Equiv.Perm.mul_apply]

/-- Any insertion is obtained from the first adjacent transposition by
conjugating with a tail transposition. -/
theorem decomposeFin_insert {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.decomposeFin.symm (p.succ, σ) =
      (permTail (Equiv.swap 0 p))⁻¹ * Equiv.swap (0 : Fin (n + 2)) 1 *
        permTail (Equiv.swap 0 p) * permTail σ := by
  have hinv : (permTail (Equiv.swap 0 p))⁻¹ = permTail (Equiv.swap 0 p) := by
    rw [← permTail_inv, Equiv.swap_inv]
  have hone : permTail (Equiv.swap 0 p) (1 : Fin (n + 2)) = p.succ := by
    rw [← Fin.succ_zero_eq_one, permTail_apply_succ, Equiv.swap_apply_left]
  have hconj : (permTail (Equiv.swap 0 p))⁻¹ * Equiv.swap (0 : Fin (n + 2)) 1 *
      permTail (Equiv.swap 0 p) = Equiv.swap 0 p.succ := by
    have h := Equiv.trans_swap_trans_symm (0 : Fin (n + 2)) 1
      (permTail (Equiv.swap 0 p))
    change (permTail (Equiv.swap 0 p))⁻¹ *
      (Equiv.swap (0 : Fin (n + 2)) 1 * permTail (Equiv.swap 0 p)) =
        Equiv.swap ((permTail (Equiv.swap 0 p))⁻¹ 0)
          ((permTail (Equiv.swap 0 p))⁻¹ 1) at h
    simpa only [← mul_assoc, hinv, permTail_apply_zero, hone] using h
  rw [hconj, decomposeFin_eq_swap_mul_tail]

end Wormholes

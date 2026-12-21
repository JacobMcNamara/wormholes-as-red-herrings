module

public import Mathlib

/-!
# Signs of permutations of Boolean pairs

Permuting whole pairs has even sign. Only the exchanges within individual
pairs contribute to the sign. A permutation on one side alone retains
the sign of the permutation of that side.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exchange the two Boolean labels when the flag is true. -/
def flip (r : Bool) : Equiv.Perm Bool := if r then Equiv.swap false true else 1

@[simp] theorem flip_apply (r b : Bool) : flip r b = Bool.xor b r := by
  cases r <;> cases b <;> decide

@[simp] theorem sign_flip (r : Bool) :
    (Equiv.Perm.sign (flip r) : ℤ) = if r then (-1 : ℤ) else 1 := by
  cases r <;> simp [flip]

/-- Permute the pairs and independently exchange their two members. -/
def paired (σ : Equiv.Perm α) (r : α → Bool) : Equiv.Perm (α × Bool) :=
  Equiv.prodCongrLeft (fun _ : Bool => σ) * Equiv.prodCongrRight (fun i => flip (r i))

omit [Fintype α] [DecidableEq α] in
@[simp] theorem paired_apply (σ : Equiv.Perm α) (r : α → Bool) (i : α) (b : Bool) :
    paired σ r (i,b) = (σ i, Bool.xor b (r i)) := by
  simp only [paired, Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply,
    Equiv.prodCongrLeft_apply, flip_apply]

/-- The pair permutation cancels from the sign. -/
theorem sign_paired (σ : Equiv.Perm α) (r : α → Bool) :
    (Equiv.Perm.sign (paired σ r) : ℤ) = ∏ i : α, if r i then (-1 : ℤ) else 1 := by
  simp only [paired, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fintype.prod_bool, Int.units_mul_self, one_mul,
    Units.coe_prod, sign_flip]

/-- The sign formula for any permutation with the specified pair action. -/
theorem sign_pair_action (e : Equiv.Perm (α × Bool)) (σ : Equiv.Perm α) (r : α → Bool)
    (h : ∀ i b, e (i,b) = (σ i, Bool.xor b (r i))) :
    (Equiv.Perm.sign e : ℤ) = ∏ i : α, if r i then (-1 : ℤ) else 1 := by
  have he : e = paired σ r := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    exact (h i b).trans (paired_apply σ r i b).symm
  rw [he, sign_paired]

/-- Act by a permutation on the false side and fix the true side. -/
def falseSide (σ : Equiv.Perm α) : Equiv.Perm (α × Bool) :=
  Equiv.prodCongrLeft (fun b : Bool => if b then 1 else σ)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem falseSide_apply_false (σ : Equiv.Perm α) (i : α) :
    falseSide σ (i,false) = (σ i,false) := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem falseSide_apply_true (σ : Equiv.Perm α) (i : α) :
    falseSide σ (i,true) = (i,true) := rfl

/-- A permutation on just one side retains its original sign. -/
theorem sign_falseSide (σ : Equiv.Perm α) :
    (Equiv.Perm.sign (falseSide σ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
  simp [falseSide, Equiv.Perm.sign_prodCongrLeft]

theorem sign_false_side (e : Equiv.Perm (α × Bool)) (σ : Equiv.Perm α)
    (hf : ∀ i, e (i,false) = (σ i,false))
    (ht : ∀ i, e (i,true) = (i,true)) :
    (Equiv.Perm.sign e : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
  have he : e = falseSide σ := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    cases b
    · exact hf i
    · exact ht i
  rw [he, sign_falseSide]

end Wormholes.PinPair

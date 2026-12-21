module

public import Wormholes.PinPairSign

/-!
# The sign of an oriented interval pairing
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv

/-- The endpoints are listed in ordered pairs. The transport from one
endpoint to its partner, after normalization by the two frame choices,
is a sign. Reversing an interval changes that sign. -/
structure Pairing (α : Type*) where
  order : Perm (α × Bool)
  weight : α × Bool → ℤˣ
  reverse : ∀ i, weight (order (i,true)) = -weight (order (i,false))

namespace Pairing

variable (pairing₁ : Pairing α)

def value (a : Perm (α × Bool)) : ℤ :=
  (Perm.sign a : ℤ) * ∏ i, (pairing₁.weight (a (i,false)) : ℤ)

def phase : ℤ := pairing₁.value pairing₁.order

theorem value_reindex (a : Perm (α × Bool)) (σ : Perm α) (r : α → Bool)
    (ha : ∀ i b, a (i,b) = pairing₁.order (σ i, Bool.xor b (r i))) :
    pairing₁.value a = pairing₁.phase := by
  have he : a = pairing₁.order * paired σ r := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    rw [ha, Perm.mul_apply, paired_apply]
  have hw (i : α) :
      (pairing₁.weight (a (i,false)) : ℤ) =
        (if r i then -1 else 1) * (pairing₁.weight (pairing₁.order (σ i,false)) : ℤ) := by
    rw [ha]
    cases r i <;> simp [pairing₁.reverse]
  have hs : (Perm.sign a : ℤ) = (Perm.sign pairing₁.order : ℤ) *
      ∏ i, if r i then (-1 : ℤ) else 1 := by
    rw [he, Perm.sign_mul, Units.val_mul, sign_paired]
  unfold phase value
  rw [hs]
  simp only [hw, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => (pairing₁.weight (pairing₁.order (i,false)) : ℤ))]
  have hsq : (∏ i, if r i then (-1 : ℤ) else 1) *
      (∏ i, if r i then (-1 : ℤ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases r i <;> simp
  rw [mul_assoc, ← mul_assoc (∏ i, if r i then (-1 : ℤ) else 1), hsq, one_mul]

/-- Changing from the first matching to the second shifts the second
half of each pair around the alternating cycle. -/
theorem sign_alternating (u v : Perm (α × Bool)) (τ : Perm α)
    (hf : ∀ i, v (i,false) = u (i,true))
    (ht : ∀ i, v (i,true) = u (τ i,false)) :
    (Perm.sign u : ℤ) * (Perm.sign v : ℤ) = (-1 : ℤ) ^ Fintype.card α * (Perm.sign τ : ℤ) := by
  have he : v = u * (falseSide τ * paired 1 (fun _ => true)) := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    cases b <;> simp [Perm.mul_apply, hf, ht]
  rw [he, Perm.sign_mul, Perm.sign_mul, Units.val_mul, Units.val_mul, sign_falseSide,
    sign_paired, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  simp [mul_comm]

theorem value_alternating (pairing₁ pairing₂ : Pairing α) (u v : Perm (α × Bool)) (τ : Perm α)
    (hf : ∀ i, v (i,false) = u (i,true))
    (ht : ∀ i, v (i,true) = u (τ i,false)) :
    pairing₁.value u * pairing₂.value v = (-1 : ℤ) ^ Fintype.card α * (Perm.sign τ : ℤ) *
      ∏ i, ((pairing₁.weight (u (i,false)) * pairing₂.weight (v (i,false)) : ℤˣ) : ℤ) := by
  simp only [value, Units.val_mul, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, sign_alternating u v τ hf ht]

end Pairing

end Wormholes.PinPair

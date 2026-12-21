module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

/-!
# Choosing compatible orientations for two matchings
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open Finset

/-- Pick one end of every interval of the first matching so as to
meet every interval of the second matching exactly once. -/
theorem exists_orientation (p : Equiv.Perm (α × Bool)) :
    ∃ r : α → Bool, Function.Bijective (fun i => (p (i,r i)).1) := by
  let t : α → Finset α := fun i => univ.image (fun b : Bool => (p (i,b)).1)
  have hall (s : Finset α) : s.card ≤ (s.biUnion t).card := by
    have h : (s ×ˢ (univ : Finset Bool)).card ≤
        ((s.biUnion t) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn p _ p.injective.injOn
      rintro ⟨i,b⟩ h
      refine mem_product.mpr ⟨mem_biUnion.mpr ⟨i,(mem_product.mp h).1,?_⟩,mem_univ _⟩
      exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
    rw [card_product, card_product, card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hsel (i : α) : ∃ b : Bool, (p (i,b)).1 = f i := by
    obtain ⟨b,_,h⟩ := mem_image.mp (hm i)
    exact ⟨b,h⟩
  choose r hr using hsel
  refine ⟨r,?_⟩
  rw [show (fun i => (p (i,r i)).1) = f from funext hr]
  exact hf.bijective_of_finite

end Wormholes.PinPair

module

public import Wormholes.SmoothHolonomy

/-!
# Transport and disjoint union of closed-component multisets
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPair

namespace Inventory
variable {α β γ : Type*} [Finite α] [Finite β] [Finite γ]

def tally (s : α → ℤˣ) : Circles := Multiplicative.ofAdd (Set.finite_univ.toFinset.val.map s)

theorem tally_equiv (e : α ≃ β) (s : α → ℤˣ) (t : β → ℤˣ) (h : ∀ i, t (e i) = s i) :
    tally t = tally s := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have he : Set.finite_univ.toFinset = (Finset.univ : Finset α) := by ext; simp
  have he' : Set.finite_univ.toFinset = (Finset.univ : Finset β) := by ext; simp
  rw [tally,tally,he,he',← Multiset.map_univ_val_equiv e,Multiset.map_map]
  rw [show (t ∘ e) = s from funext h]

theorem finite_univ (X : Type*) [Fintype X] :
    Set.finite_univ.toFinset = (Finset.univ : Finset X) := by ext; simp

theorem tally_sum (s : α ⊕ β → ℤˣ) :
    tally s = tally (s ∘ Sum.inl) * tally (s ∘ Sum.inr) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [tally,tally,tally,finite_univ (α ⊕ β),finite_univ α,finite_univ β,← Finset.univ_disjSum_univ,
    Finset.val_disjSum,Multiset.disjSum,Multiset.map_add,Multiset.map_map,Multiset.map_map]
  rfl

theorem tally_pair (e : α ⊕ β ≃ γ) (s : α → ℤˣ) (t : β → ℤˣ) (v : γ → ℤˣ)
    (hs : ∀ i, v (e (.inl i)) = s i) (ht : ∀ i, v (e (.inr i)) = t i) :
    tally v = tally s * tally t := by
  rw [tally_equiv e (Sum.elim s t) v (by rintro (i|i); exact hs i; exact ht i),tally_sum]
  rfl

end Inventory

variable {N E H : Type*} [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace H]
    {B : Set M} {C : Set N} {π : E → M} {ρ : H → N}

theorem ClosedPart.code_congr (c : ClosedPart B) (d : ClosedPart C)
    (h : HasSection π c.points ↔ HasSection ρ d.points) :
    ClosedPart.code ρ d = ClosedPart.code π c :=
  ClosedPart.code_eq _ _ _ ((ClosedPart.code_one_iff _ _).trans h)

theorem closedCodes_congr [Finite (ClosedPart B)] [Finite (ClosedPart C)]
    (e : ClosedPart B ≃ ClosedPart C)
    (h : ∀ c, HasSection π c.points ↔ HasSection ρ (e c).points) :
    closedCodes C ρ = closedCodes B π :=
  Inventory.tally_equiv e (ClosedPart.code π) (ClosedPart.code ρ)
    (fun c => c.code_congr _ (h c))

end Wormholes.SmoothOne

module

public import Wormholes.PinPairCycleHall
public import Wormholes.PinPairSign

/-!
# Alternating cycles of two perfect matchings

An ordered matching is a permutation of Boolean pairs. Reordering pairs
and reversing individual pairs leaves its underlying matching unchanged.
Two such matchings admit a common alternating cycle parametrization.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Changing only the order and orientation of the pairs. -/
def SignedReindex (a u : Equiv.Perm (α × Bool)) : Prop :=
  ∃ σ : Equiv.Perm α, ∃ r : α → Bool, u = a * paired σ r

omit [Fintype α] [DecidableEq α] in
private theorem selected_ne_complement (p : Equiv.Perm (α × Bool)) (r : α → Bool)
    (i j : α) : p (i, r i) ≠ p (j, !(r j)) := by
  intro he
  have hi : i = j := congrArg Prod.fst (p.injective he)
  subst j
  have hb : r i = !(r i) := congrArg Prod.snd (p.injective he)
  exact (by decide : ∀ t : Bool, t ≠ !t) (r i) hb

omit [DecidableEq α] in
/-- If the chosen ends meet each output pair once, so do the other ends. -/
theorem complement_bijective (p : Equiv.Perm (α × Bool)) (r : α → Bool)
    (hr : Function.Bijective (fun i => (p (i, r i)).1)) :
    Function.Bijective (fun i => (p (i, !(r i))).1) := by
  apply Function.Injective.bijective_of_finite
  intro i j hij
  obtain ⟨k, hk⟩ := hr.2 (p (i, !(r i))).1
  have hik : (p (i, !(r i))).2 ≠ (p (k, r k)).2 := by
    intro hbit
    exact selected_ne_complement p r k i (Prod.ext hk hbit.symm)
  have hjk : (p (j, !(r j))).2 ≠ (p (k, r k)).2 := by
    intro hbit
    exact selected_ne_complement p r k j (Prod.ext (hk.trans hij) hbit.symm)
  have hbit : (p (i, !(r i))).2 = (p (j, !(r j))).2 :=
    (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ hik hjk
  exact congrArg Prod.fst (p.injective (Prod.ext hij hbit))

/-- A parametrization of alternating cycles, with the first matching's block
order left unchanged. The orbits of `τ` are the alternating components. -/
theorem exists_alternating_paired (a b : Equiv.Perm (α × Bool)) :
    ∃ r s : α → Bool, ∃ σ τ : Equiv.Perm α,
      (∀ i, (b * paired σ s) (i, false) = (a * paired 1 r) (i, true)) ∧
      (∀ i, (b * paired σ s) (i, true) = (a * paired 1 r) (τ i, false)) := by
  let p : Equiv.Perm (α × Bool) := a.trans b.symm
  obtain ⟨r, hr⟩ := exists_orientation p
  let f : Equiv.Perm α := Equiv.ofBijective (fun i => (p (i, r i)).1) hr
  let g : Equiv.Perm α := Equiv.ofBijective (fun i => (p (i, !(r i))).1)
    (complement_bijective p r hr)
  let s : α → Bool := fun i => (p (i, !(r i))).2
  let τ : Equiv.Perm α := g.trans f.symm
  have hg (i : α) : (g i, s i) = p (i, !(r i)) := by rfl
  have hf (i : α) : p (τ i, r (τ i)) = (g i, !(s i)) := by
    have hfst : (p (τ i, r (τ i))).1 = g i := f.apply_symm_apply (g i)
    have hne : (p (τ i, r (τ i))).2 ≠ s i := by
      intro hb
      exact selected_ne_complement p r (τ i) i ((Prod.ext hfst hb).trans (hg i))
    apply Prod.ext
    · exact hfst
    · exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ hne
  have hp (i : α) (t : Bool) : b (p (i, t)) = a (i, t) := b.apply_symm_apply _
  refine ⟨r, s, g, τ, ?_, ?_⟩
  · intro i
    simp only [Equiv.Perm.mul_apply, paired_apply, Equiv.Perm.one_apply,
      Bool.false_xor, Bool.true_xor]
    rw [hg, hp]
  · intro i
    simp only [Equiv.Perm.mul_apply, paired_apply, Equiv.Perm.one_apply,
      Bool.false_xor, Bool.true_xor]
    rw [← hf, hp]

/-- Two perfect matchings can be signed-reindexed so that their edges
alternate around the cycles of a permutation of the pair indices. -/
theorem exists_alternating (a b : Equiv.Perm (α × Bool)) :
    ∃ u v : Equiv.Perm (α × Bool), ∃ τ : Equiv.Perm α,
      SignedReindex a u ∧ SignedReindex b v ∧
      (∀ i, v (i, false) = u (i, true)) ∧
      (∀ i, v (i, true) = u (τ i, false)) := by
  obtain ⟨r, s, σ, τ, hfalse, htrue⟩ := exists_alternating_paired a b
  exact ⟨a * paired 1 r, b * paired σ s, τ,
    ⟨1, r, rfl⟩, ⟨σ, s, rfl⟩, hfalse, htrue⟩

end Wormholes.PinPair

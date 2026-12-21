module

public import Mathlib

/-!
# Sign and weight factorization over all permutation cycles

The cycle index includes a singleton for every fixed point and one
support block for every nontrivial cycle factor. Thus no fixed points
are omitted from the product.
-/

@[expose] public noncomputable section
open scoped Classical

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All cycles, with fixed points included as singleton cycles. -/
abbrev CycleIndex (τ : Equiv.Perm α) := Function.fixedPoints τ ⊕ τ.cycleFactorsFinset

/-- The elements belonging to a cycle. -/
def cycleBlock (τ : Equiv.Perm α) : CycleIndex τ → Finset α
  | .inl i => {i.val}
  | .inr c => c.val.support

/-- Every indexed cycle has at least one element. -/
theorem cycleBlock_nonempty (τ : Equiv.Perm α) (c : CycleIndex τ) :
    (cycleBlock τ c).Nonempty := by
  cases c with
  | inl i => exact Finset.singleton_nonempty _
  | inr c => exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support

/-- Membership in a cycle block is unchanged by the permutation. -/
theorem mem_cycleBlock_apply_iff (τ : Equiv.Perm α) (c : CycleIndex τ) (i : α) :
    τ i ∈ cycleBlock τ c ↔ i ∈ cycleBlock τ c := by
  cases c with
  | inl j =>
    change τ i ∈ ({j.val} : Finset α) ↔ i ∈ ({j.val} : Finset α)
    simp only [Finset.mem_singleton]
    constructor
    · intro hi
      exact τ.injective (hi.trans j.property.symm)
    · rintro rfl
      exact j.property
  | inr c => exact Equiv.Perm.mem_cycleFactorsFinset_support c.property i

/-- Each cycle block is invariant as a finset under the permutation. -/
theorem cycleBlock_map (τ : Equiv.Perm α) (c : CycleIndex τ) :
    (cycleBlock τ c).map τ.toEmbedding = cycleBlock τ c := by
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_cycleBlock_apply_iff τ c j).mpr hj
  · intro hi
    refine ⟨τ.symm i, ?_, τ.apply_symm_apply i⟩
    apply (mem_cycleBlock_apply_iff τ c (τ.symm i)).mp
    simpa using hi

/-- Distinct cycle blocks are disjoint. -/
theorem cycleBlock_disjoint (τ : Equiv.Perm α) {c d : CycleIndex τ} (h : c ≠ d) :
    Disjoint (cycleBlock τ c) (cycleBlock τ d) := by
  cases c with
  | inl i =>
    cases d with
    | inl j =>
      apply Finset.disjoint_singleton.mpr
      intro hij
      apply h
      exact congrArg Sum.inl (Subtype.ext hij)
    | inr d =>
      apply Finset.disjoint_singleton_left.mpr
      intro hi
      have hm := Equiv.Perm.mem_cycleFactorsFinset_support_le d.property hi
      exact (Equiv.Perm.mem_support.mp hm) i.property
  | inr c =>
    cases d with
    | inl j =>
      apply Finset.disjoint_singleton_right.mpr
      intro hj
      have hm := Equiv.Perm.mem_cycleFactorsFinset_support_le c.property hj
      exact (Equiv.Perm.mem_support.mp hm) j.property
    | inr d =>
      exact (τ.cycleFactorsFinset_pairwise_disjoint c.property d.property
        (fun hcd => h (congrArg Sum.inr (Subtype.ext hcd)))).disjoint_support

/-- The cycle blocks cover the whole finite set. -/
theorem cycleBlock_union (τ : Equiv.Perm α) :
    Finset.univ.biUnion (cycleBlock τ) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases hi : τ i = i
  · exact ⟨Sum.inl ⟨i, hi⟩, Finset.mem_singleton_self i⟩
  · obtain ⟨c, hc, hci⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr hi)
    exact ⟨Sum.inr ⟨c, hc⟩, hci⟩

/-- Every element belongs to exactly one complete cycle block. -/
theorem existsUnique_cycleBlock (τ : Equiv.Perm α) (i : α) :
    ∃! c : CycleIndex τ, i ∈ cycleBlock τ c := by
  have hi : i ∈ Finset.univ.biUnion (cycleBlock τ) := by
    rw [cycleBlock_union]
    exact Finset.mem_univ i
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hi
  refine ⟨c, hc, ?_⟩
  intro d hd
  by_contra hdc
  exact Finset.disjoint_left.mp (cycleBlock_disjoint τ hdc) hd hc

/-- Multiplication of weights factors over the cycle partition. -/
theorem prod_cycleBlock (τ : Equiv.Perm α) (w : α → ℤ) :
    (∏ c : CycleIndex τ, ∏ i ∈ cycleBlock τ c, w i) = ∏ i, w i := by
  have hp : Set.PairwiseDisjoint (↑(Finset.univ : Finset (CycleIndex τ))) (cycleBlock τ) := by
    intro c _ d _ hcd
    exact cycleBlock_disjoint τ hcd
  rw [← Finset.prod_biUnion hp, cycleBlock_union]

/-- The sign after one minus sign per element is one minus sign per cycle. -/
theorem sign_cycleIndex (τ : Equiv.Perm α) :
    (-1 : ℤ) ^ Fintype.card α * (Equiv.Perm.sign τ : ℤ) =
      (-1 : ℤ) ^ Fintype.card (CycleIndex τ) := by
  have hsign : (Equiv.Perm.sign τ : ℤ) =
      (-1 : ℤ) ^ (τ.support.card + τ.cycleFactorsFinset.card) := by
    have h := congrArg (fun z : ℤˣ => (z : ℤ)) (Equiv.Perm.sign_of_cycleType τ)
    rw [Equiv.Perm.sum_cycleType] at h
    simpa [Equiv.Perm.cycleType_def] using h
  have hcard : Fintype.card α = τ.support.card + Fintype.card (Function.fixedPoints τ) := by
    rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType]
    have := Finset.card_le_univ τ.support
    omega
  have hs : (-1 : ℤ) ^ τ.support.card * (-1 : ℤ) ^ τ.support.card = 1 := by
    rw [← mul_pow]
    simp
  rw [hsign, hcard]
  simp only [CycleIndex, Fintype.card_sum, Fintype.card_coe, pow_add]
  calc
    _ = ((-1 : ℤ) ^ τ.support.card * (-1 : ℤ) ^ τ.support.card) *
        ((-1 : ℤ) ^ Fintype.card (Function.fixedPoints τ) *
          (-1 : ℤ) ^ τ.cycleFactorsFinset.card) := by ring
    _ = _ := by rw [hs, one_mul]

/-- Each cycle contributes minus the product of its weights. -/
theorem cycle_factorization (τ : Equiv.Perm α) (w : α → ℤ) :
    (-1 : ℤ) ^ Fintype.card α * (Equiv.Perm.sign τ : ℤ) * ∏ i, w i =
      ∏ c : CycleIndex τ, (- ∏ i ∈ cycleBlock τ c, w i) := by
  rw [sign_cycleIndex]
  have hn : (∏ c : CycleIndex τ, (- ∏ i ∈ cycleBlock τ c, w i)) =
      ∏ c : CycleIndex τ, (-1 : ℤ) * ∏ i ∈ cycleBlock τ c, w i := by
    apply Finset.prod_congr rfl
    intro c _
    ring
  rw [hn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, prod_cycleBlock]

end Wormholes.PinPair

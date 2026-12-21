module

public import Wormholes.BoundaryPermutationLiftBase
public import Wormholes.BoundaryPermutations

/-!
# Lifting finite permutations to repeated boundaries

The tensor-sum carrier identifies a repeated boundary with a finite set
of positions carrying copies of the original carrier. Identity, product,
tail extension and the first transposition have geometric realizations.
Permutation induction gives every realization; faithfulness makes its
choice unique and supplies all permutation laws.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.FaithfulCarrier

universe v

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
    (K : FaithfulCarrier.{v} boundaryOps)

set_option allowUnsafeReducibility true
attribute [local reducible] TensorData.powerObj

/-- Add the first position to a collection of labeled carrier elements. -/
def consEquiv (α : Type*) (n : ℕ) : α ⊕ (Fin n × α) ≃ Fin (n + 1) × α where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr (i, a) => (i.succ, a)
  invFun z := Fin.cases (Sum.inl z.2) (fun i => Sum.inr (i, z.2)) z.1
  left_inv z := by
    rcases z with a | ⟨i, a⟩ <;> rfl
  right_inv z := by
    rcases z with ⟨i, a⟩
    induction i using Fin.cases <;> rfl

/-- The carrier of a right-associated tensor power is its set of positions
times the original carrier, with the empty tensor power having no positions. -/
def powerEquiv (A : Obj) : ∀ n, K.carrier (disjointUnion.powerObj spatial A n) ≃ Fin n × K.carrier A
  | 0 => by
      letI := K.empty
      exact Equiv.equivOfIsEmpty _ _
  | n + 1 => (K.tensor A (disjointUnion.powerObj spatial A n)).trans
      ((Equiv.sumCongr (Equiv.refl _) (powerEquiv A n)).trans (consEquiv (K.carrier A) n))

@[simp] theorem powerEquiv_symm_zero (A : Obj) (n : ℕ) (a : K.carrier A) :
    (K.powerEquiv A (n + 1)).symm (0, a) =
      (K.tensor A (disjointUnion.powerObj spatial A n)).symm (Sum.inl a) := rfl

@[simp] theorem powerEquiv_symm_succ (A : Obj) (n : ℕ) (i : Fin n) (a : K.carrier A) :
    (K.powerEquiv A (n + 1)).symm (i.succ, a) =
      (K.tensor A (disjointUnion.powerObj spatial A n)).symm
        (Sum.inr ((K.powerEquiv A n).symm (i, a))) := rfl

/-- A geometric identification realizes a permutation precisely when it
permutes the position coordinate and preserves the carrier element. -/
def RealizesPermutation (A : Obj) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (u : boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)) : Prop :=
  ∀ i a, K.map u ((K.powerEquiv A n).symm (i, a)) =
    (K.powerEquiv A n).symm (σ i, a)

theorem realizes_ident (A : Obj) (n : ℕ) :
    K.RealizesPermutation A n 1 (boundaryOps.ident (disjointUnion.powerObj spatial A n)) := by
  intro i a
  exact K.ident _ _

theorem realizes_comp (A : Obj) (n : ℕ) {σ τ : Equiv.Perm (Fin n)}
    {u w : boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)}
    (hu : K.RealizesPermutation A n σ u) (hw : K.RealizesPermutation A n τ w) :
    K.RealizesPermutation A n (σ * τ) (boundaryOps.comp u w) := by
  intro i a
  rw [K.comp, hw, hu]
  rfl

theorem realizes_tail (A : Obj) (n : ℕ) {σ : Equiv.Perm (Fin n)}
    {u : boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)}
    (hu : K.RealizesPermutation A n σ u) :
    K.RealizesPermutation A (n + 1) (permTail σ) (boundaryOps.pair (boundaryOps.ident A) u) := by
  intro i a
  induction i using Fin.cases with
  | zero => rw [permTail_apply_zero, K.powerEquiv_symm_zero, K.pair_inl, K.ident]
  | succ j => rw [permTail_apply_succ, K.powerEquiv_symm_succ,
      K.powerEquiv_symm_succ, K.pair_inr, hu]

theorem realizes_front (A : Obj) (n : ℕ) :
    K.RealizesPermutation A (n + 2) (Equiv.swap 0 1)
      (boundaryOps.frontSwap A (disjointUnion.powerObj spatial A n)) := by
  intro i a
  induction i using Fin.cases with
  | zero =>
    rw [Equiv.swap_apply_left, ← Fin.succ_zero_eq_one,
      K.powerEquiv_symm_zero, K.powerEquiv_symm_succ, K.powerEquiv_symm_zero]
    simp only [frontSwap, K.comp, K.reassoc_left, K.pair_inl, K.swap_inl, K.assoc_middle]
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right, ← Fin.succ_zero_eq_one,
        K.powerEquiv_symm_succ, K.powerEquiv_symm_zero, K.powerEquiv_symm_zero]
      simp only [frontSwap, K.comp, K.reassoc_middle, K.pair_inl, K.swap_inr, K.assoc_left]
    | succ k =>
      have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
        simpa only [← Fin.succ_zero_eq_one, ne_eq, Fin.succ_inj] using Fin.succ_ne_zero k
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [K.powerEquiv_symm_succ, frontSwap, K.comp, K.reassoc_right,
        K.pair_inr, K.ident, K.assoc_right]

/-- Every finite permutation is induced by a geometric boundary identification. -/
theorem exists_realizes (A : Obj) : ∀ n (σ : Equiv.Perm (Fin n)),
    ∃ u, K.RealizesPermutation A n σ u := by
  apply permutation_induction
  · intro n
    exact ⟨boundaryOps.ident _, K.realizes_ident A n⟩
  · intro n σ τ hσ hτ
    obtain ⟨u, hu⟩ := hσ
    obtain ⟨w, hw⟩ := hτ
    exact ⟨boundaryOps.comp u w, K.realizes_comp A n hu hw⟩
  · intro n σ hσ
    obtain ⟨u, hu⟩ := hσ
    exact ⟨boundaryOps.pair (boundaryOps.ident A) u, K.realizes_tail A n hu⟩
  · intro n
    exact ⟨boundaryOps.frontSwap A (disjointUnion.powerObj spatial A n), K.realizes_front A n⟩

/-- Faithfulness makes a realization of a prescribed permutation unique. -/
theorem realizes_ext (A : Obj) (n : ℕ) {σ : Equiv.Perm (Fin n)}
    {u w : boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)}
    (hu : K.RealizesPermutation A n σ u) (hw : K.RealizesPermutation A n σ w) : u = w := by
  apply K.ext
  intro x
  obtain ⟨⟨i, a⟩, rfl⟩ := (K.powerEquiv A n).symm.surjective x
  exact (hu i a).trans (hw i a).symm

/-- Choose the uniquely determined geometric realization of a permutation. -/
def reorder (A : Obj) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n) :=
  Classical.choose (K.exists_realizes A n σ)

theorem reorder_realizes (A : Obj) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    K.RealizesPermutation A n σ (K.reorder A n σ) :=
  Classical.choose_spec (K.exists_realizes A n σ)

/-- The faithful carrier produces all boundary permutation operations and laws. -/
def permutations (A : Obj) : boundaryOps.Permutations A where
  reorder := K.reorder A
  one n := K.realizes_ext A n (K.reorder_realizes A n 1) (K.realizes_ident A n)
  mul n σ τ := K.realizes_ext A n (K.reorder_realizes A n (σ * τ))
    (K.realizes_comp A n (K.reorder_realizes A n σ) (K.reorder_realizes A n τ))
  tail n σ := K.realizes_ext A (n + 1) (K.reorder_realizes A (n + 1) (permTail σ))
    (K.realizes_tail A n (K.reorder_realizes A n σ))
  front n := K.realizes_ext A (n + 2) (K.reorder_realizes A (n + 2) (Equiv.swap 0 1))
    (K.realizes_front A n)

end Wormholes.TracePairingData.BoundaryOps.FaithfulCarrier

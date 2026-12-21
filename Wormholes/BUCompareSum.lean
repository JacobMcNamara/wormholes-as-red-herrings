module

public import Wormholes.BUCompact
public import Wormholes.BUFiniteRanges

/-!
# Unitary comparison of orthogonal sums

The finite comparison operators lie in the closed unit ball. A weak-star
cluster arrow has the prescribed restriction to every summand because
each restriction is eventually constant. Orthogonality identifies the
adjoint on those summands. If the summands detect endomorphisms, the
comparison arrow is unitary.
-/

@[expose] public noncomputable section

open CategoryTheory Filter

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {κ : Type w} {Y : CBU.{w} bordisms partitionFunction traceFolds} (X : κ →
    CBU.{w} bordisms partitionFunction traceFolds) (j : ∀ i, X i ⟶ Y)

/-- The comparison on a finite collection of summands, zero on all others. -/
def partialCompare (s : Finset κ) : sum X ⟶ Y :=
  ∑ i ∈ s, dagger (ιSum X i) ≫ j i

theorem ιSum_partialCompare {s : Finset κ} {i : κ} (h : i ∈ s) :
    ιSum X i ≫ partialCompare X j s = j i := by
  classical
  rw [partialCompare, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i h,
    ← Category.assoc, ιSum_dagger, Category.id_comp]
  intro k _ hk
  rw [← Category.assoc, ιSum_dagger_ne X hk.symm]
  simp

variable (hi : ∀ i, j i ≫ dagger (j i) = 𝟙 (X i))
  (ho : ∀ i k, i ≠ k → j i ≫ dagger (j k) = 0)

include hi ho

theorem partialCompare_comp_dagger {s : Finset κ} {i : κ} (h : i ∈ s) :
    partialCompare X j s ≫ dagger (j i) = dagger (ιSum X i) := by
  classical
  rw [partialCompare, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i h,
    Category.assoc, hi, Category.comp_id]
  intro k _ hk
  rw [Category.assoc, ho k i hk]
  simp

theorem partialCompare_dagger (s : Finset κ) :
    partialCompare X j s ≫ dagger (partialCompare X j s) = partialRange X s := by
  have hd : dagger (partialCompare X j s) = ∑ i ∈ s, dagger (j i) ≫ ιSum X i := by
    change (daggerEquiv (sum X) Y) (∑ i ∈ s, dagger (ιSum X i) ≫ j i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change dagger (dagger (ιSum X i) ≫ j i) = _
    rw [dagger_comp, dagger_dagger]
  rw [hd, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [← Category.assoc, partialCompare_comp_dagger X j hi ho h]

theorem partialCompare_norm_le (s : Finset κ) : ‖partialCompare X j s‖ ≤ 1 := by
  have h := partial_norm_le X s
  rw [← partialCompare_dagger X j hi ho s, cstar_identity] at h
  nlinarith

/-- Every orthogonal family of isometries induces an isometry out of the
sum, with the prescribed restrictions on the family and its adjoint. -/
theorem exists_sum_isometry :
    ∃ u : sum X ⟶ Y, u ≫ dagger u = 𝟙 (sum X) ∧
      (∀ i, ιSum X i ≫ u = j i) ∧ (∀ i, j i ≫ dagger u = ιSum X i) := by
  classical
  obtain ⟨u, _, hu⟩ := exists_weak_mapClusterPt (partialCompare X j) atTop
    (partialCompare_norm_le X j hi ho)
  have h₁ (i : κ) : ιSum X i ≫ u = j i := by
    have hc := hu.continuousAt_comp (continuous_weak_precomp (V := Y) (ιSum X i)).continuousAt
    simp only [Function.comp_def, fromWeak_weak] at hc
    have hw : weak (ιSum X i ≫ u) ∈ ({weak (j i)} : Set (WeakDual ℂ (Predual (X i) Y))) := by
      apply isClosed_singleton.mem_of_mapClusterPt hc
      filter_upwards [eventually_finset_mem_atTop i] with s hs
      exact congrArg weak (ιSum_partialCompare X j hs)
    change weak (ιSum X i ≫ u) = weak (j i) at hw
    simpa only [fromWeak_weak] using congrArg fromWeak hw
  have h₂ (i : κ) : j i ≫ dagger u = ιSum X i := by
    apply (daggerEquiv (X i) (sum X)).injective
    change dagger (j i ≫ dagger u) = dagger (ιSum X i)
    rw [dagger_comp, dagger_dagger]
    apply sum_hom_ext X
    intro k
    rw [← Category.assoc, h₁]
    by_cases hk : k = i
    · subst k
      rw [hi, ιSum_dagger]
    · rw [ho k i hk, ιSum_dagger_ne X hk]
  refine ⟨u, ?_, h₁, h₂⟩
  apply sum_hom_ext X
  intro i
  rw [← Category.assoc, h₁, h₂, Category.comp_id]

/-- A family which also detects all endomorphisms of its target exhibits
that target as a unitary copy of the prescribed orthogonal sum. -/
theorem exists_sum_unitary
    (ht : ∀ f g : Y ⟶ Y, (∀ i, j i ≫ f = j i ≫ g) → f = g) :
    ∃ e : sum X ≅ Y, e.inv = dagger e.hom ∧ ∀ i, ιSum X i ≫ e.hom = j i := by
  obtain ⟨u, hu, h₁, h₂⟩ := exists_sum_isometry X j hi ho
  have hv : dagger u ≫ u = 𝟙 Y := by
    apply ht
    intro i
    rw [← Category.assoc, h₂, h₁, Category.comp_id]
  exact ⟨⟨u, dagger u, hu, hv⟩, rfl, h₁⟩

end Wormholes.TracePairingData.CBU

module

public import Wormholes.BUSumMatrix
public import Wormholes.BUCompact

/-!
# Weak-star limits of bounded operator matrices

Each entry is weak-star continuous by separate normality of composition.
On bounded families the entries determine the limit by compactness of the
closed norm ball. In particular the finite rectangular truncations converge
weak-star to the original arrow.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type w} (X : ι → CBU.{w} bordisms partitionFunction traceFolds) (Y : κ →
    CBU.{w} bordisms partitionFunction traceFolds)
  {α : Type*} {ℓ : Filter α} {g : α → (sum X ⟶ sum Y)} {f : sum X ⟶ sum Y}

/-- Each matrix entry is weak-star continuous, without a bound on the net. -/
theorem continuous_weak_sumEntry (i : ι) (j : κ) :
    Continuous (fun φ : WeakDual ℂ (Predual (sum X) (sum Y)) =>
      weak (sumEntry X Y (fromWeak φ) i j)) :=
  normal_precomp (ιSum X i) (g := fun φ => fromWeak φ ≫ dagger (ιSum Y j))
    (continuous_weak_postcomp (X := sum X) (dagger (ιSum Y j)))

theorem tendsto_sumEntry (h : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)))
    (i : ι) (j : κ) :
    Tendsto (fun a => weak (sumEntry X Y (g a) i j)) ℓ (𝓝 (weak (sumEntry X Y f i j))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_weak_sumEntry X Y i j).continuousAt.tendsto.comp h

/-- Every existing cluster point is determined by its entries. -/
theorem weak_cluster_eq_of_sumEntry {φ : WeakDual ℂ (Predual (sum X) (sum Y))}
    (hc : MapClusterPt φ ℓ (fun a => weak (g a)))
    (h : ∀ i j, Tendsto (fun a => weak (sumEntry X Y (g a) i j)) ℓ
      (𝓝 (weak (sumEntry X Y f i j)))) : φ = weak f := by
  have he : fromWeak φ = f := by
    apply sumEntry_ext X Y
    intro i j
    have heij := hc.continuousAt_comp (continuous_weak_sumEntry X Y i j).continuousAt
    simp only [Function.comp_def, fromWeak_weak] at heij
    have heq := eq_of_nhds_neBot (heij.clusterPt.mono (h i j))
    simpa only [fromWeak_weak] using congrArg fromWeak heq
  exact (weak_fromWeak φ).symm.trans (congrArg weak he)

/-- On an eventually bounded family, entrywise weak-star convergence implies
weak-star convergence of the arrows. -/
theorem tendsto_weak_of_sumEntry {M : ℝ} (hb : ∀ᶠ a in ℓ, ‖g a‖ ≤ M)
    (h : ∀ i j, Tendsto (fun a => weak (sumEntry X Y (g a) i j)) ℓ
      (𝓝 (weak (sumEntry X Y f i j)))) :
    Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) := by
  apply (isCompact_weak_ball (sum X) (sum Y) M).tendsto_nhds_of_unique_mapClusterPt
  · simpa only [Set.mem_ofPred_eq, fromWeak_weak] using hb
  · intro φ _ hc
    exact weak_cluster_eq_of_sumEntry X Y hc h

theorem tendsto_weak_iff_sumEntry {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M) :
    Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) ↔
      ∀ i j, Tendsto (fun a => weak (sumEntry X Y (g a) i j)) ℓ
        (𝓝 (weak (sumEntry X Y f i j))) :=
  ⟨tendsto_sumEntry X Y, tendsto_weak_of_sumEntry X Y (Eventually.of_forall hb)⟩

/-- The net of finite rectangles converges weak-star to the given arrow. -/
theorem tendsto_weak_finiteMatrix_entries (f : sum X ⟶ sum Y) :
    Tendsto (fun p : Finset ι × Finset κ =>
      weak (finiteMatrix X Y (sumEntry X Y f) p.1 p.2)) atTop (𝓝 (weak f)) := by
  classical
  apply tendsto_weak_of_sumEntry X Y (M := ‖f‖)
  · exact Eventually.of_forall fun p => finiteMatrix_entries_norm_le X Y f p.1 p.2
  · intro i j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (({i}, {j}) : Finset ι × Finset κ)] with p hp
    exact congrArg weak (sumEntry_finiteMatrix X Y (sumEntry X Y f)
      (hp.1 (Finset.mem_singleton_self i)) (hp.2 (Finset.mem_singleton_self j))).symm

end Wormholes.TracePairingData.CBU

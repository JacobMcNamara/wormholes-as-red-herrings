module

public import Wormholes.BUSumMatrix
public import Wormholes.BUWeakSum

/-!
# Weak-star multiplication of morphism matrices

Insert the orthogonal resolution of the identity on the intermediate sum.
Separate normality of composition sends the resolution to the weak-star
matrix product without a countability restriction.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- A weak-star sum can be composed with fixed arrows on both sides. -/
theorem hasSum_weak_comp {A B C E : CBU.{w} bordisms partitionFunction traceFolds} {α : Type*}
    (u : A ⟶ B) (v : C ⟶ E) {f : α → (B ⟶ C)} {g : B ⟶ C}
    (h : HasSum (fun a => weak (f a)) (weak g)) :
    HasSum (fun a => weak (u ≫ f a ≫ v)) (weak (u ≫ g ≫ v)) := by
  have ht : Tendsto (fun s : Finset α => weak (∑ a ∈ s, f a)) atTop (𝓝 (weak g)) := by
    have he (s : Finset α) : weak (∑ a ∈ s, f a) = ∑ a ∈ s, weak (f a) :=
      map_sum (weakLinear B C) f s
    simp_rw [he]
    exact h
  have hc : Continuous (fun φ : WeakDual ℂ (Predual B C) => weak (u ≫ fromWeak φ ≫ v)) :=
    normal_precomp u (g := fun φ => fromWeak φ ≫ v) (continuous_weak_postcomp (X := B) v)
  have hl := hc.continuousAt.tendsto.comp ht
  simp only [Function.comp_def, fromWeak_weak, Preadditive.sum_comp, Preadditive.comp_sum] at hl
  have he (s : Finset α) : weak (∑ a ∈ s, u ≫ f a ≫ v) =
      ∑ a ∈ s, weak (u ≫ f a ≫ v) :=
    map_sum (weakLinear A E) (fun a => u ≫ f a ≫ v) s
  simp_rw [he] at hl
  exact hl

variable {ι κ ν : Type w} (X : ι → CBU.{w} bordisms partitionFunction traceFolds)
  (Y : κ → CBU.{w} bordisms partitionFunction traceFolds) (V : ν → CBU.{w} bordisms partitionFunction traceFolds)

@[simp] theorem sumEntry_id (i : ι) :
    sumEntry X X (𝟙 (sum X)) i i = 𝟙 (X i) := by
  rw [sumEntry, Category.id_comp, ιSum_dagger]

theorem sumEntry_id_ne {i j : ι} (h : i ≠ j) :
    sumEntry X X (𝟙 (sum X)) i j = 0 := by
  rw [sumEntry, Category.id_comp, ιSum_dagger_ne X h]

@[simp] theorem sumEntry_zero (i : ι) (j : κ) :
    sumEntry X Y 0 i j = 0 := by
  rw [sumEntry, Limits.zero_comp, Limits.comp_zero]

theorem sumEntry_add (f g : sum X ⟶ sum Y) (i : ι) (j : κ) :
    sumEntry X Y (f + g) i j = sumEntry X Y f i j + sumEntry X Y g i j := by
  simp only [sumEntry, Preadditive.add_comp, Preadditive.comp_add]

theorem sumEntry_smul (c : ℂ) (f : sum X ⟶ sum Y) (i : ι) (j : κ) :
    sumEntry X Y (c • f) i j = c • sumEntry X Y f i j := by
  simp only [sumEntry, Linear.smul_comp, Linear.comp_smul]

/-- The entry of a composite is the weak-star sum over the intermediate
index. The index may be infinite or empty. -/
theorem sumEntry_comp (f : sum X ⟶ sum Y) (g : sum Y ⟶ sum V) (i : ι) (k : ν) :
    HasSum (fun j => weak (sumEntry X Y f i j ≫ sumEntry Y V g j k))
      (weak (sumEntry X V (f ≫ g) i k)) := by
  have h := hasSum_weak_comp (ιSum X i ≫ f) (g ≫ dagger (ιSum V k))
    (f := fun j => dagger (ιSum Y j) ≫ ιSum Y j) (weak_sum_identity Y)
  simpa only [sumEntry, Category.id_comp, Category.assoc] using h

end Wormholes.TracePairingData.CBU

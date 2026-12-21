module

public import Wormholes.BUCompareSum
public import Wormholes.BUMatrixProduct
public import Wormholes.BUTensorWeakSum

/-!
# Distribution of disjoint union over orthogonal sums

Tensoring the weak-star resolution of the identity with the identity of
a fixed object produces another resolution of the identity. In each
variable the resulting orthogonal family determines a unique unitary
from the sum of the tensor products to the tensor product with the sum.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {ι : Type w}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)

/-- A weak-star resolution of the identity detects every outgoing arrow. -/
theorem hom_ext_of_weak_sum {X : ι → CBU.{w} bordisms partitionFunction traceFolds}
    {Y V : CBU.{w} bordisms partitionFunction traceFolds}
    (j : ∀ i, X i ⟶ Y) (hs : HasSum (fun i => weak (dagger (j i) ≫ j i)) (weak (𝟙 Y)))
    {f g : Y ⟶ V} (h : ∀ i, j i ≫ f = j i ≫ g) : f = g := by
  have hf := hasSum_weak_comp (𝟙 Y) f (f := fun i => dagger (j i) ≫ j i) hs
  have hg := hasSum_weak_comp (𝟙 Y) g (f := fun i => dagger (j i) ≫ j i) hs
  simp only [Category.id_comp, Category.assoc, h] at hf
  simp only [Category.id_comp, Category.assoc] at hg
  simpa only [fromWeak_weak] using congrArg fromWeak (hf.unique hg)

local infixr:70 " ⊠ " => tensor partialComposition cylinders gluing
local infixr:70 " ⊠ₘ " => tensorMap partialComposition cylinders gluing

section Left

variable (X : ι → CBU.{w} bordisms partitionFunction traceFolds) (Y : CBU.{w} bordisms partitionFunction
  traceFolds)

theorem tensor_weak_sum_left :
    HasSum (fun i => weak (dagger (ιSum X i ⊠ₘ 𝟙 Y) ≫ (ιSum X i ⊠ₘ 𝟙 Y)))
      (weak (𝟙 (sum X ⊠ Y))) := by
  simp only [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp]
  simpa only [tensorMap_id] using hasSum_tensorMap_left partialComposition cylinders gluing (𝟙 Y)
    (f₀ := 𝟙 (sum X)) (f := fun i => dagger (ιSum X i) ≫ ιSum X i)
    (weak_sum_identity X)

theorem exists_distributeLeft :
    ∃ e : sum (fun i => X i ⊠ Y) ≅ (sum X ⊠ Y), e.inv = dagger e.hom ∧
      ∀ i, ιSum (fun i => X i ⊠ Y) i ≫ e.hom = (ιSum X i ⊠ₘ 𝟙 Y) := by
  refine exists_sum_unitary (fun i => X i ⊠ Y) (fun i => ιSum X i ⊠ₘ 𝟙 Y) ?_ ?_ ?_
  · intro i
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ιSum_dagger, Category.id_comp,
      tensorMap_id]
  · intro i k hik
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ιSum_dagger_ne X hik,
      tensorMap_zero_left]
  · intro f g h
    exact hom_ext_of_weak_sum (fun i => ιSum X i ⊠ₘ 𝟙 Y) (tensor_weak_sum_left partialComposition cylinders
      gluing X Y) h

/-- Distribution over the first variable. -/
def distributeLeft : sum (fun i => X i ⊠ Y) ≅ (sum X ⊠ Y) :=
  (exists_distributeLeft partialComposition cylinders gluing X Y).choose

theorem distributeLeft_unitary :
    (distributeLeft partialComposition cylinders gluing X Y).inv = dagger (distributeLeft partialComposition
      cylinders gluing X Y).hom :=
  (exists_distributeLeft partialComposition cylinders gluing X Y).choose_spec.1

theorem ιSum_distributeLeft (i : ι) :
    ιSum (fun i => X i ⊠ Y) i ≫ (distributeLeft partialComposition cylinders gluing X Y).hom =
      (ιSum X i ⊠ₘ 𝟙 Y) :=
  (exists_distributeLeft partialComposition cylinders gluing X Y).choose_spec.2 i

theorem distributeLeft_unique (e : sum (fun i => X i ⊠ Y) ≅ (sum X ⊠ Y))
    (he : ∀ i, ιSum (fun i => X i ⊠ Y) i ≫ e.hom = (ιSum X i ⊠ₘ 𝟙 Y)) :
    e = distributeLeft partialComposition cylinders gluing X Y := by
  apply Iso.ext
  apply sum_hom_ext
  intro i
  rw [he, ιSum_distributeLeft]

end Left

section Right

variable (X : CBU.{w} bordisms partitionFunction traceFolds) (Y : ι → CBU.{w} bordisms partitionFunction
  traceFolds)

theorem tensor_weak_sum_right :
    HasSum (fun i => weak (dagger (𝟙 X ⊠ₘ ιSum Y i) ≫ (𝟙 X ⊠ₘ ιSum Y i)))
      (weak (𝟙 (X ⊠ sum Y))) := by
  simp only [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp]
  simpa only [tensorMap_id] using hasSum_tensorMap_right partialComposition cylinders gluing (𝟙 X)
    (g₀ := 𝟙 (sum Y)) (g := fun i => dagger (ιSum Y i) ≫ ιSum Y i)
    (weak_sum_identity Y)

theorem exists_distributeRight :
    ∃ e : sum (fun i => X ⊠ Y i) ≅ (X ⊠ sum Y), e.inv = dagger e.hom ∧
      ∀ i, ιSum (fun i => X ⊠ Y i) i ≫ e.hom = (𝟙 X ⊠ₘ ιSum Y i) := by
  refine exists_sum_unitary (fun i => X ⊠ Y i) (fun i => 𝟙 X ⊠ₘ ιSum Y i) ?_ ?_ ?_
  · intro i
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ιSum_dagger, Category.id_comp,
      tensorMap_id]
  · intro i k hik
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ιSum_dagger_ne Y hik,
      tensorMap_zero_right]
  · intro f g h
    exact hom_ext_of_weak_sum (fun i => 𝟙 X ⊠ₘ ιSum Y i) (tensor_weak_sum_right partialComposition cylinders
      gluing X Y) h

/-- Distribution over the second variable. -/
def distributeRight : sum (fun i => X ⊠ Y i) ≅ (X ⊠ sum Y) :=
  (exists_distributeRight partialComposition cylinders gluing X Y).choose

theorem distributeRight_unitary :
    (distributeRight partialComposition cylinders gluing X Y).inv = dagger (distributeRight partialComposition
      cylinders gluing X Y).hom :=
  (exists_distributeRight partialComposition cylinders gluing X Y).choose_spec.1

theorem ιSum_distributeRight (i : ι) :
    ιSum (fun i => X ⊠ Y i) i ≫ (distributeRight partialComposition cylinders gluing X Y).hom =
      (𝟙 X ⊠ₘ ιSum Y i) :=
  (exists_distributeRight partialComposition cylinders gluing X Y).choose_spec.2 i

theorem distributeRight_unique (e : sum (fun i => X ⊠ Y i) ≅ (X ⊠ sum Y))
    (he : ∀ i, ιSum (fun i => X ⊠ Y i) i ≫ e.hom = (𝟙 X ⊠ₘ ιSum Y i)) :
    e = distributeRight partialComposition cylinders gluing X Y := by
  apply Iso.ext
  apply sum_hom_ext
  intro i
  rw [he, ιSum_distributeRight]

end Right
end Wormholes.TracePairingData.CBU

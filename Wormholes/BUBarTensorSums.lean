module

public import Wormholes.BUBarTensorOrder
public import Wormholes.BUBarSumMap
public import Wormholes.BUReindexNatural

/-!
# Tensor comparison for conjugation on Hilbert sums

Both orders use the specified geometric comparison on each summand.
Reversing the factors also reverses the product index. The bounded
geometric naturality squares then imply naturality on the full sums.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : BUSum.{w} bordisms partitionFunction traceFolds}

/-- A matrix component of conjugation is the geometric conjugate of that component. -/
theorem barSumMap_component (f : X ⟶ X') (i : X.Index) (k : X'.Index) :
    BUSum.component (barSumMap symmetricLaws unitorLaws f) i k =
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (BUSum.component f i k) :=
  barSumMap_entry symmetricLaws unitorLaws f i k

section Ordered

variable (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
  (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

/-- The order-preserving geometric comparison, extended to arbitrary sums. -/
def barSumTensor (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensor disjointUnion (barSum kets X) (barSum kets Y) ⟶ barSum kets (BUSum.tensor disjointUnion X Y) :=
  BUSum.reindex (X := BUSum.tensor disjointUnion (barSum kets X) (barSum kets Y))
    (Y := barSum kets (BUSum.tensor disjointUnion X Y)) symmetricLaws (Equiv.refl _)
    (fun p => μ (X.summand p.1) (Y.summand p.2))

@[simp] theorem barSumTensor_dagger (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    barSumTensor symmetricLaws μ X Y ≫ BUSum.dagger (barSumTensor symmetricLaws μ X Y) = 𝟙 _ := by
  unfold barSumTensor
  apply BUSum.reindex_dagger

@[simp] theorem dagger_barSumTensor (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.dagger (barSumTensor symmetricLaws μ X Y) ≫ barSumTensor symmetricLaws μ X Y = 𝟙 _ := by
  unfold barSumTensor
  apply BUSum.dagger_reindex

include hμ in
theorem barSumTensor_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (barSumMap symmetricLaws unitorLaws f) (barSumMap symmetricLaws unitorLaws g) ≫
      barSumTensor symmetricLaws μ X' Y' =
    barSumTensor symmetricLaws μ X Y ≫
      barSumMap symmetricLaws unitorLaws (BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition
        cylinders symmetricLaws.coherent.gluing f g) := by
  unfold barSumTensor
  apply BUSum.reindex_natural
  rintro ⟨i,j⟩ ⟨k,l⟩
  dsimp only [Equiv.refl_apply]
  rw [BUSum.component_tensorMap, barSumMap_component, barSumMap_component,
    barSumMap_component, BUSum.component_tensorMap]
  exact barVnFunctor_tensor symmetricLaws unitorLaws partitionFunction traceFolds μ hμ (BUSum.component f i k)
    (BUSum.component g j l)

end Ordered

section Reversed

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

/-- The order-reversing comparison, with the two summand indices interchanged. -/
def barSumTensorRev (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensor disjointUnion (barSum kets Y) (barSum kets X) ⟶ barSum kets (BUSum.tensor disjointUnion X Y) :=
  BUSum.reindex (X := BUSum.tensor disjointUnion (barSum kets Y) (barSum kets X))
    (Y := barSum kets (BUSum.tensor disjointUnion X Y)) symmetricLaws (Equiv.prodComm X.Index Y.Index)
    (fun p => ν (X.summand p.1) (Y.summand p.2))

@[simp] theorem barSumTensorRev_dagger (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    barSumTensorRev symmetricLaws ν X Y ≫ BUSum.dagger (barSumTensorRev symmetricLaws ν X Y) = 𝟙 _ := by
  unfold barSumTensorRev
  apply BUSum.reindex_dagger

@[simp] theorem dagger_barSumTensorRev (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.dagger (barSumTensorRev symmetricLaws ν X Y) ≫ barSumTensorRev symmetricLaws ν X Y = 𝟙 _ := by
  unfold barSumTensorRev
  apply BUSum.dagger_reindex

include boundaryGeometry hν in
theorem barSumTensorRev_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (barSumMap symmetricLaws unitorLaws g) (barSumMap symmetricLaws unitorLaws f) ≫
      barSumTensorRev symmetricLaws ν X' Y' =
    barSumTensorRev symmetricLaws ν X Y ≫
      barSumMap symmetricLaws unitorLaws (BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition
        cylinders symmetricLaws.coherent.gluing f g) := by
  unfold barSumTensorRev
  apply BUSum.reindex_natural
  rintro ⟨i,j⟩ ⟨k,l⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [BUSum.component_tensorMap, barSumMap_component, barSumMap_component,
    barSumMap_component, BUSum.component_tensorMap]
  exact barVnFunctor_of_reversed symmetricLaws unitorLaws partitionFunction traceFolds boundaryGeometry ν hν
    (BUSum.component f i k) (BUSum.component g j l)

end Reversed

end Wormholes.TracePairingData.CBU

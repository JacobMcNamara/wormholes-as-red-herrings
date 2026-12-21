module

public import Wormholes.BUBarSquareTensorLabel
public import Wormholes.BUBarTensorSums
public import Wormholes.BUBarSumUnitary
public import Wormholes.BUReindexTensor

/-!
# Testing tensor compatibility of double conjugation on Hilbert sums

The composite comparison acts on each pair of labels by the indicated
geometric path. This computes its action on arbitrary vectors at once.
One-term sums recover the condition for each individual pair of labels.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))

theorem barSumUnitary_reindex (X : BUSum.{w} bordisms partitionFunction traceFolds) :
    barSumUnitary symmetricLaws X = BUSum.reindex (X := X) (Y := barSum kets (barSum kets X)) symmetricLaws
      (Equiv.refl _) (fun i => boundaryOps.double (X.summand i)) := by
  apply BUSum.arrow_ext
  intro A x
  apply lp.ext
  rfl

/-- Conjugation transports each summand of a reindexing independently. -/
theorem barSumMap_reindex_apply {X Y : BUSum.{w} bordisms partitionFunction traceFolds}
    (e : Y.Index ≃ X.Index) (v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j))
    (A : Obj) (x : (barSum kets X).overlapSpace A) (j : Y.Index) :
    (barSumMap symmetricLaws unitorLaws (BUSum.reindex symmetricLaws e v)).val A x j =
      ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (v j))).val A
        (x (e j)) := rfl

/-- The first two arrows of the comparison apply the paired doubles
followed by the tensor comparison at the conjugate boundaries. -/
theorem barSumUnitary_tensor_reindex (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (barSumUnitary symmetricLaws X) (barSumUnitary symmetricLaws Y) ≫
      barSumTensor symmetricLaws μ (barSum kets X) (barSum kets Y) =
    BUSum.reindex (X := BUSum.tensor disjointUnion X Y)
      (Y := barSum kets (BUSum.tensor disjointUnion (barSum kets X) (barSum kets Y))) symmetricLaws
        (Equiv.refl _)
      (fun p => doubleTensorPost μ (X.summand p.1) (Y.summand p.2)) := by
  rw [barSumUnitary_reindex, barSumUnitary_reindex]
  unfold barSumTensor
  erw [BUSum.tensorMap_reindex, BUSum.reindex_comp]
  apply BUSum.arrow_ext
  intro A x
  apply lp.ext
  rfl

theorem barSumTensor_square_apply (X Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : (BUSum.tensor disjointUnion X Y).overlapSpace A) (i : X.Index) (j : Y.Index) :
    (BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (barSumUnitary symmetricLaws X) (barSumUnitary symmetricLaws Y) ≫
      barSumTensor symmetricLaws μ (barSum kets X) (barSum kets Y) ≫
      barSumMap symmetricLaws unitorLaws (barSumTensor symmetricLaws μ X Y)).val A x (i,j) =
    (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (doubleTensorPost μ (X.summand i) (Y.summand j)) ≫
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (μ (X.summand i) (Y.summand j)))).val A (x (i,j)) := by
  rw [← Category.assoc, barSumUnitary_tensor_reindex, BUSum.comp_apply]
  unfold barSumTensor
  erw [barSumMap_reindex_apply, BUSum.reindex_apply]
  rfl

/-- The square on arbitrary sums holds exactly when it holds for each
pair of spatial manifolds. -/
theorem barSumTensor_square_iff (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
    (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
      (kets.bar (disjointUnion.obj A B))) :
    (∀ X Y : BUSum.{w} bordisms partitionFunction traceFolds,
      BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
        (barSumUnitary symmetricLaws X) (barSumUnitary symmetricLaws Y) ≫
        barSumTensor symmetricLaws μ (barSum kets X) (barSum kets Y) ≫ barSumMap symmetricLaws unitorLaws
          (barSumTensor symmetricLaws μ X Y) =
      barSumUnitary symmetricLaws (BUSum.tensor disjointUnion X Y)) ↔ DoubleTensorCompatible symmetricLaws
        unitorLaws partitionFunction traceFolds μ := by
  constructor
  · intro h B C
    let X := BUSum.singleton.{w} (⟨B⟩ : CBUvN bordisms partitionFunction traceFolds)
    let Y := BUSum.singleton.{w} (⟨C⟩ : CBUvN bordisms partitionFunction traceFolds)
    apply Subtype.ext
    funext A
    apply ContinuousLinearMap.ext
    intro z
    have he := barSumTensor_square_apply symmetricLaws unitorLaws μ X Y A
      (lp.single 2 (PUnit.unit, PUnit.unit) z) PUnit.unit PUnit.unit
    rw [h X Y, barSumUnitary_apply, lp.single_apply_self] at he
    exact he.symm
  · intro h X Y
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    funext p
    rcases p with ⟨i,j⟩
    rw [barSumTensor_square_apply, h]
    rfl

end Wormholes.TracePairingData.CBU

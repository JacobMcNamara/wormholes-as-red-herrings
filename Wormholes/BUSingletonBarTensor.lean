module

public import Wormholes.BUBarSquareTensorSums
public import Wormholes.BUTensorEmbedding

/-!
# Reversed conjugation on singleton tensor products

Collapsing the singleton product index commutes with the reversed
comparison. The only relabeling in the collapse is the identity, which
the geometric conjugation functor preserves.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 48000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))

private theorem conjugate_collapse (X Y : CBUvN bordisms partitionFunction traceFolds) (A : Obj)
    (x : (CBU.barSum kets (tensor disjointUnion (singleton.{w} X) (singleton Y))).overlapSpace A) :
    (CBU.barSumMap symmetricLaws unitorLaws (tensorSingleton symmetricLaws X Y)).val A x PUnit.unit =
      x (PUnit.unit, PUnit.unit) := by
  unfold tensorSingleton
  rw [CBU.barSumMap_reindex_apply, symmetricLaws.ketBoundaryIsos.postArrow_ident partitionFunction
    symmetricLaws.glue traceFolds symmetricLaws.posts]
  erw [(CBU.barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map_id]
  rfl

private theorem collapse (X Y : CBUvN bordisms partitionFunction traceFolds) (A : Obj)
    (x : (tensor disjointUnion (singleton.{w} X) (singleton Y)).overlapSpace A) :
    (tensorSingleton symmetricLaws X Y).val A x PUnit.unit = x (PUnit.unit, PUnit.unit) := by
  unfold tensorSingleton
  rw [reindex_apply, symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident]

theorem barSumTensorRev_singleton (X Y : CBUvN bordisms partitionFunction traceFolds) :
    CBU.barSumTensorRev symmetricLaws ν (singleton.{w} X) (singleton Y) ≫
      CBU.barSumMap symmetricLaws unitorLaws (tensorSingleton symmetricLaws X Y) =
    tensorSingleton symmetricLaws ((CBU.barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj
      Y)
      ((CBU.barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj X) ≫
        amplify (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (ν X.obj Y.obj)) := by
  apply arrow_ext
  intro A x
  apply lp.ext
  funext i
  cases i
  refine (conjugate_collapse symmetricLaws unitorLaws X Y A ((CBU.barSumTensorRev symmetricLaws ν (singleton X)
    (singleton Y)).val A x)).trans ?_
  exact congrArg (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (ν X.obj Y.obj))
    (collapse symmetricLaws ((CBU.barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj Y)
      ((CBU.barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj X) A x).symm

end Wormholes.TracePairingData.BUSum

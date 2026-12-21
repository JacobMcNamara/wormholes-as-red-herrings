module

public import Wormholes.BUSingletonUnit
public import Wormholes.BUEmbeddingTensorAssoc

/-!
# Unit compatibility of the tensor comparison on geometric objects

On an embedded boundary, inserting the empty boundary and identifying
the tensor product with the disjoint union acts by geometric relabeling.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)

attribute [local irreducible] CBU.instCategory BUSum.instCategory

theorem embeddingTensor_insertL (A : CBUvN bordisms partitionFunction traceFolds) :
    (insertL symmetricLaws unitorLaws (embedding.{w}.obj A)).hom ≫
      (embeddingTensor symmetricLaws ⟨spatial.empty⟩ A).hom =
      embedding.{w}.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.unitL A.obj)) := by
  have l := ambient_insertL symmetricLaws unitorLaws (embedding.{w}.obj A)
  have c := ambient_embeddingTensor.{w} symmetricLaws ⟨spatial.empty⟩ A
  have r := ambient_embeddingMap.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
    symmetricLaws.glue traceFolds (boundaryOps.unitL A.obj))
  exact (l.comp c).eq r (BUSum.tensorSingleton_insertL symmetricLaws A)

theorem embeddingTensor_insertR (A : CBUvN bordisms partitionFunction traceFolds) :
    (insertR symmetricLaws unitorLaws (embedding.{w}.obj A)).hom ≫
      (embeddingTensor symmetricLaws A ⟨spatial.empty⟩).hom =
      embedding.{w}.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.unitR A.obj)) := by
  have l := ambient_insertR symmetricLaws unitorLaws (embedding.{w}.obj A)
  have c := ambient_embeddingTensor.{w} symmetricLaws A ⟨spatial.empty⟩
  have r := ambient_embeddingMap.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
    symmetricLaws.glue traceFolds (boundaryOps.unitR A.obj))
  exact (l.comp c).eq r (BUSum.tensorSingleton_insertR symmetricLaws A)

end Wormholes.TracePairingData.CBU

module

public import Wormholes.BUEmbeddingTensorAssoc

/-!
# Exchange on embedded boundaries

On two embedded boundaries the symmetry in the completed category
intertwines the tensor comparisons with the geometric boundary swap.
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
  (symmetricLaws : boundaryOps.SymmetricLaws)

attribute [local irreducible] CBU.instCategory BUSum.instCategory

set_option maxHeartbeats 50000 in
/-- The tensor comparison preserves the geometric swap. -/
theorem embeddingTensor_swap (A B : CBUvN bordisms partitionFunction traceFolds) :
    (tensorSwap symmetricLaws (embedding.{w}.obj A) (embedding.{w}.obj B)).hom ≫
        (embeddingTensor symmetricLaws B A).hom =
      (embeddingTensor symmetricLaws A B).hom ≫
        embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.swap A.obj B.obj)) := by
  have l₁ := ambient_tensorSwap symmetricLaws (embedding.{w}.obj A) (embedding.obj B)
  have l₂ := ambient_embeddingTensor.{w} symmetricLaws B A
  have r₁ := ambient_embeddingTensor.{w} symmetricLaws A B
  have r₂ := ambient_embeddingMap.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
    symmetricLaws.glue traceFolds (boundaryOps.swap A.obj B.obj))
  exact (l₁.comp l₂).eq (r₁.comp r₂) (BUSum.tensorSingleton_swap symmetricLaws A B)

end Wormholes.TracePairingData.CBU

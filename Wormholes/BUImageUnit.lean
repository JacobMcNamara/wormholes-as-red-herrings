module

public import Wormholes.BUSingletonUnit
public import Wormholes.BUImagePost
public import Wormholes.BUImageTensor

/-!
# Unit comparison for represented projections

The two diagrams use the identity support on the empty boundary.
After applying both ambient comparisons the remaining square is the
one for a single spatial manifold.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  (unitorLaws : boundaryOps.UnitorLaws) {X : ProjectorImage bordisms partitionFunction traceFolds}

namespace CBU

theorem projection_insertL (x : X.HSProjector) :
    (insertL symmetricLaws unitorLaws (ofProjector.{w} X)).hom ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        (imageUnit spatial partitionFunction traceFolds).hom (𝟙 (ofProjector X)) ≫
      (imageTensor symmetricLaws (identityProjector partitionFunction traceFolds spatial.empty) X).hom =
    imageMap (symmetricLaws.unitLIso x unitorLaws).hom := by
  have p := (ambient_projectionUnit.{w} spatial partitionFunction traceFolds).tensor (AmbientMap.id
    (ofProjector.{w} X))
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  refine ((ambient_insertL symmetricLaws unitorLaws (ofProjector.{w} X)).comp
    (p.comp (ambient_imageTensor symmetricLaws (identityProjector partitionFunction traceFolds spatial.empty)
      X))).eq
    (ambient_imageUnitL symmetricLaws unitorLaws x) ?_
  erw [BUSum.tensorMap_id, Category.id_comp]
  exact BUSum.tensorSingleton_insertL symmetricLaws (baseObject X)

theorem projection_insertR (x : X.HSProjector) :
    (insertR symmetricLaws unitorLaws (ofProjector.{w} X)).hom ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue (𝟙
        (ofProjector X)) (imageUnit spatial partitionFunction traceFolds).hom ≫
      (imageTensor symmetricLaws X (identityProjector partitionFunction traceFolds spatial.empty)).hom =
    imageMap (symmetricLaws.unitRIso x unitorLaws).hom := by
  have p := (AmbientMap.id (ofProjector.{w} X)).tensor (ambient_projectionUnit.{w} spatial partitionFunction
    traceFolds)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  refine ((ambient_insertR symmetricLaws unitorLaws (ofProjector.{w} X)).comp
    (p.comp (ambient_imageTensor symmetricLaws X (identityProjector partitionFunction traceFolds
      spatial.empty)))).eq
    (ambient_imageUnitR symmetricLaws unitorLaws x) ?_
  erw [BUSum.tensorMap_id, Category.id_comp]
  exact BUSum.tensorSingleton_insertR symmetricLaws (baseObject X)

end CBU
end Wormholes.TracePairingData

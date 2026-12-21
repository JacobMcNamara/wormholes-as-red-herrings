module

public import Wormholes.BUTensorEmbedding
public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUImageEmbedding

/-!
# The empty boundary and singleton identifications

The unit in the projection completion has full support on the singleton
empty boundary. Inserting this summand on either side and collapsing the
index pair acts by precisely the geometric unit insertion.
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

namespace BUSum

theorem tensorSingleton_insertL (A : CBUvN bordisms partitionFunction traceFolds) :
    insertL symmetricLaws (singleton.{w} A) ≫ tensorSingleton symmetricLaws ⟨spatial.empty⟩ A =
      amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.unitL A.obj)) := by
  apply arrow_ext
  intro B x
  apply lp.ext
  funext i
  exact symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident (disjointUnion.obj
    spatial.empty A.obj)) symmetricLaws.posts.ident
    (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction B (boundaryOps.unitL A.obj) (x i))

theorem tensorSingleton_insertR (A : CBUvN bordisms partitionFunction traceFolds) :
    insertR symmetricLaws (singleton.{w} A) ≫ tensorSingleton symmetricLaws A ⟨spatial.empty⟩ =
      amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.unitR A.obj)) := by
  apply arrow_ext
  intro B x
  apply lp.ext
  funext i
  exact symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident (disjointUnion.obj
    A.obj spatial.empty)) symmetricLaws.posts.ident
    (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction B (boundaryOps.unitR A.obj) (x i))

end BUSum

namespace CBU

variable (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) (traceFolds :
  bordisms.TraceFolds)

/-- The comparison from the tensor unit to the one-boundary identity projection. -/
def imageUnit : tensorUnit.{w} spatial partitionFunction traceFolds ≅ ofProjector.{w}
    (identityProjector partitionFunction traceFolds spatial.empty) := by
  refine restrictUnitary (X := tensorUnit.{w} spatial partitionFunction traceFolds)
    (Y := ofProjector.{w} (identityProjector partitionFunction traceFolds spatial.empty))
    (𝟙 (BUSum.tensorUnit spatial partitionFunction traceFolds)) ?_ ?_ ?_
  · exact (Category.id_comp _).trans (BUSum.dagger_id (BUSum.tensorUnit.{w} spatial partitionFunction
      traceFolds))
  · exact (Category.comp_id _).trans (BUSum.dagger_id (BUSum.tensorUnit.{w} spatial partitionFunction
      traceFolds))
  · exact congrArg (fun p : BUSum.tensorUnit.{w} spatial partitionFunction traceFolds ⟶
      BUSum.tensorUnit spatial partitionFunction traceFolds => 𝟙 _ ≫ p)
      (ofProjector_identity_projector.{w} (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)).symm

theorem imageUnit_unitary :
    (imageUnit.{w} spatial partitionFunction traceFolds).inv = dagger (imageUnit.{w} spatial partitionFunction
      traceFolds).hom := rfl

theorem ambient_projectionUnit :
    AmbientMap (imageUnit.{w} spatial partitionFunction traceFolds).hom (𝟙 (BUSum.tensorUnit spatial
      partitionFunction traceFolds)) := by
  unfold imageUnit
  apply AmbientMap.restrict

end CBU
end Wormholes.TracePairingData

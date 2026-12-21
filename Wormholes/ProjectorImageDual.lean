module

public import Wormholes.TransposeLaws
public import Wormholes.HSProjectorLaws

/-!
# The dual of the image of a Hilbert–Schmidt projector (§8.2)

Transpose the projector representing X to the conjugate spatial
manifold. Its transpose is a self-adjoint idempotent with the
same Hilbert–Schmidt norm. Under (3.31), compression by the source
and target projectors becomes the action of the projector for
Y ⊔ X̄ on the ket.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem dual_self :
    bordisms.dagger partitionFunction (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj
      x.ket) =
      symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket := by
  rw [symmetricLaws.ketBoundaryIsos.transposeEnd_dagger partitionFunction traceFolds symmetricLaws.glue,
    x.self cylinders]

theorem dual_idem :
    compose partitionFunction traceFolds _ _ _ (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction
      X.obj x.ket)
      (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket) =
        symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket := by
  rw [← symmetricLaws.ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds symmetricLaws.glue,
    x.idem cylinders]

/-- The image of the transposed projector, representing X̄. -/
def dualObj : ProjectorImage bordisms partitionFunction traceFolds :=
  ProjectorImage.ofKet partitionFunction traceFolds _ (symmetricLaws.dual_self x) (symmetricLaws.dual_idem x)

def dualHSProjector : (symmetricLaws.dualObj x).HSProjector :=
  ProjectorImage.hsProjectorOfKet partitionFunction traceFolds _ (symmetricLaws.dual_self x)
    (symmetricLaws.dual_idem x)

@[simp] theorem dualHSProjector_ket : (symmetricLaws.dualHSProjector x).ket = symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket :=
  rfl

@[simp] theorem dualObj_obj : (symmetricLaws.dualObj x).obj = kets.bar X.obj := rfl

theorem dual_norm : ‖(symmetricLaws.dualHSProjector x).ket‖ = ‖x.ket‖ :=
  (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).norm_map _

theorem ket_compression (a : bordisms.HSHom partitionFunction X.obj Y.obj) :
    compose partitionFunction traceFolds _ _ _ (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector
      x)).ket (kets.ketHomUnitary partitionFunction _ _ a) =
      kets.ketHomUnitary partitionFunction _ _ (compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ y.ket a) x.ket) := by
  change compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ y.ket
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket))
    (kets.ketHomUnitary partitionFunction _ _ a) = _
  rw [symmetricLaws.ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds symmetricLaws.glue,
    symmetricLaws.ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds symmetricLaws.glue]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

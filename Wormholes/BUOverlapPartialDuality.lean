module

public import Wormholes.CompletedPartialDuality
public import Wormholes.KetNaturality

/-!
# Partial duality on 𝒞_BU^HS(A → B)

Form the ket with boundary B ⊔ Ā, exchange the components,
and take B to the incoming boundary as B̄. The result is a
Hilbert–Schmidt morphism ∅ ⊔ B̄ → Ā. We retain ∅ here to
apply the unitor separately in `transposeOverlap`.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B : Obj}

def dualizeKetOutput (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction (disjointUnion.obj
      spatial.empty (kets.bar B)) (kets.bar A) :=
  (kets.ketHomUnitary partitionFunction A B).trans
    ((symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.swap B
      (kets.bar A))).trans
      (symmetricLaws.dualizeRightOutputUnitary partitionFunction spatial.empty (kets.bar A) B))

theorem dualizeKetOutput_ket (b : bordisms.Hom A B) :
    dualizeKetOutput symmetricLaws partitionFunction A B (bordisms.ket partitionFunction b) =
      bordisms.ket partitionFunction (symmetricLaws.ketBoundaryIsos.dualizeRightOutput spatial.empty
        (kets.bar A) B
        (boundaryOps.post (boundaryOps.swap B (kets.bar A)) (kets.ketBordism A B b))) := by
  simp only [dualizeKetOutput, LinearIsometryEquiv.trans_apply, kets.ketHomUnitary_ket,
    symmetricLaws.ketBoundaryIsos.postUnitary_ket, symmetricLaws.dualizeRightOutputUnitary_ket]

theorem dualizeKetOutput_comp (f : bordisms.HSHom partitionFunction A A)
    (g : bordisms.HSHom partitionFunction B B) (b : bordisms.HSHom partitionFunction A B) :
    dualizeKetOutput symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _
      (compose partitionFunction traceFolds _ _ _ g b) f) =
      compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ (symmetricLaws.ketBoundaryIsos.transposeEnd
          partitionFunction A f) (dualizeKetOutput symmetricLaws partitionFunction A B b))
        (disjointUnion.tensor partitionFunction _ _ _ _ (spatial.emptyKet partitionFunction)
          (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g)) := by
  simp only [dualizeKetOutput, LinearIsometryEquiv.trans_apply]
  rw [← symmetricLaws.ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds
    symmetricLaws.glue, ← symmetricLaws.ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds
    symmetricLaws.glue,
    KetBoundaryIsos.swap_compose partitionFunction traceFolds
      symmetricLaws.coherent, ← symmetricLaws.dualizeRightOutput_comp traceFolds]
  unfold SpatialData.emptyKet
  rw [spatial.unit_right]

theorem transposeEnd_cylinder (A : Obj) {t : ℝ} (ht : 0 < t) :
    symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction A (bordisms.ket partitionFunction
      (cylinders.cyl A t)) = bordisms.ket partitionFunction (cylinders.cyl (kets.bar A) t) := by
  rw [symmetricLaws.ketBoundaryIsos.transposeEnd_ket partitionFunction symmetricLaws.glue,
    cylinders.self A t ht, symmetricLaws.glue.cylinder A t ht]

end Wormholes.TracePairingData.CBU

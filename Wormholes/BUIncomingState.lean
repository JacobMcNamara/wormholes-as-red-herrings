module

public import Wormholes.BUKetCompositeThroughEmpty
public import Wormholes.BUOverlapKet

/-!
# Incoming bordisms as states on Ā

A bordism A → ∅ gives a bordism ∅ → ∅ ⊔ Ā by (3.31).
Use ∅ ⊔ Ā ≅ Ā and pass to Hilbert spaces. The resulting unitary
identifies 𝒞_BU^HS(A → ∅) with ℋ_{Ā}.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open BoundaryOps

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (unitorLaws :
    boundaryOps.UnitorLaws)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) {A B C : Obj}

def incomingState (A : Obj) : bordisms.HSHom partitionFunction A spatial.empty ≃ₗᵢ[ℂ]
    (partitionFunction.kernel (kets.bar A)).Hilbert :=
  (bordisms.homKernel partitionFunction A spatial.empty).relabelUnitary (partitionFunction.kernel (kets.bar A))
    (fun f => spatial.prepare _ (incomingPreparation ketBoundaryIsos A f))
    ((spatial.prepare _).surjective.comp (incomingPreparation ketBoundaryIsos A).surjective)
    (by intro f g; rw [bordisms.homKernel_value, partitionFunction.kernel_value, spatial.pairing, tracePairing_incomingPreparation])

theorem incomingState_ket (f : bordisms.Hom A spatial.empty) :
    incomingState ketBoundaryIsos partitionFunction A (bordisms.ket partitionFunction f) =
      (partitionFunction.kernel (kets.bar A)).ket (spatial.prepare _ (incomingPreparation ketBoundaryIsos A
        f)) :=
  (bordisms.homKernel partitionFunction A spatial.empty).relabelUnitary_ket (partitionFunction.kernel
    (kets.bar A))
    (fun f => spatial.prepare _ (incomingPreparation ketBoundaryIsos A f))
    ((spatial.prepare _).surjective.comp (incomingPreparation ketBoundaryIsos A).surjective)
    (by intro f g; rw [bordisms.homKernel_value, partitionFunction.kernel_value, spatial.pairing, tracePairing_incomingPreparation]) f

include gluing unitorLaws in
theorem universalKetUnitary_pair_ket
    (x : bordisms.Hom spatial.empty B) (y : bordisms.Hom A spatial.empty) :
    universalKetUnitary kets partitionFunction A B (compose partitionFunction traceFolds A spatial.empty B
      (bordisms.ket partitionFunction x) (bordisms.ket partitionFunction y)) =
      (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))).ket
        (spatial.prepare _ (pairPreparation boundaryOps x (incomingPreparation ketBoundaryIsos A y))) := by
  rw [universalKetUnitary_compose_ket, ketBordism_comp_empty gluing ketBoundaryIsos unitorLaws]

end Wormholes.TracePairingData.CBU

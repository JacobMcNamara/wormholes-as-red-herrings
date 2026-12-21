module

public import Wormholes.BUOverlap
public import Wormholes.BUYonedaFunctor

/-!
# W*-Yoneda for the objects prepared by spatial manifolds A and B

The isometry of (7.58) identifies the sum of the μ-summands with
the Hilbert space of morphisms from A to B. In each summand it sends
a pure tensor to the state obtained from the two half-ER bridges.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

def forManifolds (A B : Obj) :
    Overlap sectors cylinders (prepared.{w} partitionFunction traceFolds A)
      (prepared.{w} partitionFunction traceFolds B) ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction A B :=
  overlapEquiv.{w} sectors cylinders A B

@[simp] theorem forManifolds_pure (A B : Obj) (i : sectors.Index)
    (y : HomFromSector.{w} sectors cylinders i B) (x : HomToSector.{w} sectors cylinders i A) :
    forManifolds sectors cylinders A B (pure sectors cylinders i y x) = pairHalfERBridges sectors cylinders
      A B i y x :=
  overlapEquiv_pure sectors cylinders A B i y x

end Overlap
end Wormholes.TracePairingData.CBU

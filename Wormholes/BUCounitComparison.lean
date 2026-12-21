module

public import Wormholes.BUKetComponents
public import Wormholes.BUIdentity

/-!
# The evaluations in the resolution are the adjunction counits

This identifies the maps obtained from the Hilbert coefficient universal
property with the inclusions used in the unitary decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 1200000

theorem ketCounit_evaluation (i : sectors.Index) (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    ketCounit.{t} sectors cylinders i X = evaluation.{t} sectors cylinders i X := by
  unfold ketCounit evaluation coeff
  rfl

theorem ketAdjunction_evaluation (i : sectors.Index) (X : CBU.{max v r t} bordisms partitionFunction
    traceFolds) :
    (ketAdjunction.{t} sectors cylinders i).counit.app X = evaluation.{t} sectors cylinders i X :=
  (ketAdjunction_counit.{t} sectors cylinders i X).trans (ketCounit_evaluation.{t} sectors cylinders i X)

theorem resolution_counit (i : sectors.Index) (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    sectorInclusion.{t} sectors cylinders X i ≫ (resolution.{t} sectors cylinders X).hom =
      (ketAdjunction.{t} sectors cylinders i).counit.app X :=
  (resolution_inclusion.{t} sectors cylinders X i).trans (ketAdjunction_evaluation.{t} sectors cylinders i
    X).symm

end Wormholes.TracePairingData.CBU

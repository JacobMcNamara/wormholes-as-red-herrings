module

public import Wormholes.PowerTwice
public import Wormholes.DualTensorMorphisms
public import Wormholes.MixedPowers

/-!
# The two positive prefixes for every sector and every degree
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
set_option maxHeartbeats 1600000 in
def powerTwin : MorphismDiagrams.TwinPrefix (symmetricLaws.powerPrefix sectors twistLaws i)
    (symmetricLaws.sign twistLaws sectors i) where
  next := symmetricLaws.powerTwice sectors twistLaws i
  single := symmetricLaws.powerTwice_inl sectors twistLaws i
  swap := symmetricLaws.powerTwice_swap sectors twistLaws i


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

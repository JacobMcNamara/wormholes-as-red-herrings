module

public import Wormholes.FiberNatural
public import Wormholes.FiberPureEven
public import Wormholes.GradedFactorization

/-!
# Graded factorization on the constructed state spaces
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

/-- A unitary block for every pair suffices for the tensor product and its
naturality and parity laws. The source unitors, associators and swaps will
also require the coherence equations on the blocks. -/
def fiberFactorization (twistLaws : boundaryOps.TwistLaws) :
    (sectors.fiberEvolution cylinders spatial).GradedFactorization disjointUnion where
  pure := symmetricLaws.fiberPure sectors tensorators
  pure_inner := symmetricLaws.fiberPure_inner sectors tensorators
  pure_dense := symmetricLaws.fiberPure_dense sectors tensorators
  naturality := symmetricLaws.fiberPure_natural sectors tensorators
  grade := symmetricLaws.fiberGrade sectors twistLaws
  even_unit := symmetricLaws.fiberGrade_empty sectors twistLaws
  even_op := symmetricLaws.fiberGrade_op sectors twistLaws
  even_pure := symmetricLaws.fiberPure_even sectors tensorators twistLaws

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

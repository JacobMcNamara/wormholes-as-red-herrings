module

public import Wormholes.FiberStrong
public import Wormholes.FiberAtEmpty
public import Wormholes.EuclideanEvolution

/-!
# The dagger functor on the extended Hilbert spaces (9.10)

The action of a bordism preserves the direct sum over μ and acts
as the identity on the factor ℂ^{d_μ}. We use `fiberOp_strong`
for non-degeneracy (4.8). The tensorators needed for (4.9) will
be constructed separately.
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

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

variable (spatial : bordisms.SpatialData)

/-- The multiplicities are the integral candidates, prior to choosing the
tensorator matrices. The cylinder and unit laws hold on the entire sum. -/
def fiberEvolution : EuclideanEvolution spatial partitionFunction cylinders where
  stateSpace A := ↥(sectors.extendedHilbert cylinders A)
  emptyUnitary := sectors.fiberEmptyUnitary cylinders spatial
  op := sectors.fiberOp cylinders
  comp := sectors.fiberOp_comp cylinders
  adjoint := sectors.fiberOp_adjoint cylinders
  scalar := sectors.fiberOp_scalar cylinders spatial
  nondegenerate := sectors.fiberOp_strong cylinders

@[simp] theorem fiberEvolution_one :
    (sectors.fiberEvolution cylinders spatial).one = sectors.emptyBasisTensor cylinders spatial :=
  sectors.fiberEmptyUnitary_symm_one cylinders spatial

end SectorRepresentatives
end Wormholes.TracePairingData

module

public import Wormholes.FiberFactorization
public import Wormholes.FiberAssoc
public import Wormholes.FiberGenUnit
public import Wormholes.FiberSwap
public import Wormholes.TensoratorExistence

/-!
# A non-degenerate theory from a solution on the simple sectors
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

/-- From a simultaneous solution on the simple sectors, construct a
non-degenerate graded theory on the original boundaries and bordisms.
The completion uses an arbitrary Hilbert direct sum, with one multiplicity
space for each chosen sector. -/
def fiberTheory (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors unitorLaws twistLaws) :
    QFTWithSpinStatistics.{max v₀ r₀} boundaryOps partitionFunction := by
  have hL : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws := by
    obtain ⟨hl,hr,hb,_⟩ := (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws
      tensorators).mp hT
    exact ⟨hl,hr,hb⟩
  exact
    { evolution := sectors.fiberEvolution cylinders spatial
      gradedTensor := symmetricLaws.fiberFactorization sectors tensorators twistLaws
      map := sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
      post := sectors.fiberPost_regularL cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
      ident := sectors.fiberPost_ident cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
        symmetricLaws.posts
      comp := sectors.fiberPost_comp cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
        symmetricLaws.posts
      pair := symmetricLaws.fiberPure_pair sectors tensorators
      unitL := fun A x => (symmetricLaws.fiberPure_unitL sectors tensorators unitorLaws twistLaws hL A x).trans
        (congrArg (fun z => symmetricLaws.fiberPure sectors tensorators spatial.empty A z x)
          (sectors.fiberEvolution_one cylinders spatial).symm)
      unitR := fun A x => (symmetricLaws.fiberPure_unitR sectors tensorators unitorLaws twistLaws hL A x).trans
        (congrArg (fun z => symmetricLaws.fiberPure sectors tensorators A spatial.empty x z)
          (sectors.fiberEvolution_one cylinders spatial).symm)
      assoc := symmetricLaws.fiberPure_assoc sectors tensorators unitorLaws twistLaws hT
      reassoc := symmetricLaws.fiberPure_reassoc sectors tensorators unitorLaws twistLaws hT
      swap := symmetricLaws.fiberPure_swap sectors tensorators unitorLaws twistLaws hL
      twist := fun _ _ => rfl }

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

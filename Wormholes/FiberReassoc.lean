module

public import Wormholes.FiberPost

/-!
# The reverse boundary associator acts by the inverse operator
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

theorem fiberPost_assoc_reassoc (A B C : Obj) (x : sectors.extendedHilbert cylinders (disjointUnion.obj A
    (disjointUnion.obj B C))) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.assoc A B C)
      (sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.reassoc A
        B C) x) = x := by
  apply lp.ext
  funext d
  apply Subtype.ext
  let V := disjointUnion.obj A (disjointUnion.obj B C)
  let a := boundaryOps.assoc A B C
  let b := boundaryOps.reassoc A B C
  have h := symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction a b (boundaryOps.ident V)
    (fun f => (symmetricLaws.posts.ident f).trans (symmetricLaws.posts.assoc_reassoc f).symm) (x d).val
  rw [symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident V)
    symmetricLaws.posts.ident] at h
  exact h.symm

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

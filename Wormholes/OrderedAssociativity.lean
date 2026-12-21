module

public import Wormholes.AssociativityCycle
public import Wormholes.AssociativityReverse
public import Wormholes.AssociativityUnits
public import Wormholes.OrderedTriples

/-!
# Testing two orders of each nonunit triple suffices

For any linear order on the simple labels, it suffices to test triples
with a minimal first label. Repeated labels are allowed. The symmetry
arguments only require geometric equalities of boundary relabelings.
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
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hc : boundaryOps.CyclicLaw) (hr : boundaryOps.ReversalLaw) (ord : LinearOrder sectors.Index)

include tri hc hr

theorem coherentTensorators_iff_finite_ordered :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteOrdered sectors unitorLaws twistLaws ord :=
  symmetricLaws.coherentTensorators_iff_finite_ordered_of_symmetry sectors unitorLaws twistLaws ord
    (symmetricLaws.associates_unit sectors unitorLaws twistLaws tri)
    (fun T ht => symmetricLaws.associates_cycle sectors unitorLaws twistLaws T ht hc)
    (fun T ht => symmetricLaws.associates_reverse sectors unitorLaws twistLaws T ht hr)

theorem coherentTensorators_iff_local_ordered (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (h₀ : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∀ s : Finset (symmetricLaws.OrderedTest sectors ord), ∃ T ∈ symmetricLaws.linearSolutions sectors
        unitorLaws twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.orderedSectorPairs sectors ord s, T ij =
          tensorators ij :=
  (symmetricLaws.coherentTensorators_iff_finite_ordered sectors unitorLaws twistLaws tri hc hr ord).trans
    (symmetricLaws.local_ordered sectors unitorLaws twistLaws ord tensorators h₀)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

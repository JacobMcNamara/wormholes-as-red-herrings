module

public import Wormholes.ReconstructionStatements
public import Wormholes.BoundaryActions

/-!
# Unitary isomorphisms composed with cylinders

For β > 0 compose u : B ⟶ B′ with C_B(β). The result is a bordism.
This realizes the unitors, associator and symmetry on cylinders.
For use in intermediate arguments, `QFTWithSpinStatistics` records
θ̂_B = (−1)^F̂_B. Theorem `QFTWithBilinearTensorMap.spin_statistics` derives
that equality from the QFT axioms and the geometric identities.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace BoundaryOps
variable (boundaryOps : BoundaryOps kets)

/-- The displayed bordisms are the indicated unitary isomorphisms
composed with cylinders C_B(t) for t > 0. -/
structure IsomorphismsOnCylinders (identities : AnalyticData kets) : Prop where
  unitL : ∀ A t, 0 < t → identities.collars.reversals.unL A t = boundaryOps.post (boundaryOps.unitL A)
    (cylinders.cyl A t)
  unitR : ∀ A t, 0 < t → identities.collars.reversals.unR A t = boundaryOps.post (boundaryOps.unitR A)
    (cylinders.cyl A t)
  assoc : ∀ A B C t, 0 < t → identities.collars.assoc A B C t =
    boundaryOps.post (boundaryOps.assoc A B C) (disjointUnion.pair (disjointUnion.pair (cylinders.cyl A t)
      (cylinders.cyl B t)) (cylinders.cyl C t))
  swap : ∀ A B t, 0 < t → identities.collars.swap A B t =
    boundaryOps.post (boundaryOps.swap A B) (disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl B t))
  exchangeCylindersLeft : ∀ A t, 0 < t → identities.collars.reversals.exchangeCylindersLeft A t =
    boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (disjointUnion.pair (disjointUnion.pair
      (cylinders.cyl A t)
      (cylinders.cyl (kets.bar A) t)) (cylinders.cyl A t))
  exchangeCylindersRight : ∀ A t, 0 < t → identities.collars.reversals.exchangeCylindersRight A t =
    boundaryOps.post (boundaryOps.exchangeOuterRight A (kets.bar A)) (disjointUnion.pair (cylinders.cyl
      (kets.bar A) t)
      (disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl (kets.bar A) t)))
  double : ∀ A t, 0 < t → identities.twice.double A t = boundaryOps.post (boundaryOps.double A)
    (cylinders.cyl A t)
  exchange : ∀ A t, 0 < t → identities.twice.exchange A t =
    boundaryOps.post (boundaryOps.exchange A) (disjointUnion.pair (cylinders.cyl A t)
      (cylinders.cyl (kets.bar A) t))

end BoundaryOps

/-- The QFT with the action of unitary isomorphisms of spatial manifolds
and the identity θ̂_B = (−1)^F̂_B. -/
structure QFTWithSpinStatistics (boundaryOps : BoundaryOps kets) (partitionFunction :
    PartitionFunction reflection)
    extends QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction where
  twist : ∀ A x, map (boundaryOps.twist A) x = (gradedTensor.grade A).parity x

end Wormholes.TracePairingData

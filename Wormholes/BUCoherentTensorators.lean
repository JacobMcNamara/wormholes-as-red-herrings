module

public import Wormholes.BordismSewing
public import Wormholes.TensoratorExistence
public import Wormholes.SourcePentagon
public import Wormholes.SourceHexagon

/-!
# Existence of the tensorators (9.11) from the bordism identities

The unit, symmetry and associativity equations must all hold for
the same tensorators. The triangle, involutivity, pentagon and
hexagon identities hold on the underlying sets. We also use partial
duality for C_A(β) ⊔ C_{B ⊔ C}(β) with β > 0, for arbitrary A, B and C.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms₁ : TracePairingData reflection}
  {spatial : bordisms₁.SpatialData} {disjointUnion : bordisms₁.TensorData} {cylinders₁ :
    bordisms₁.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders₁} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms₁.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry :
    boundaryOps.BoundaryGeometry)
  (sectors : SectorRepresentatives bordisms₁ partitionFunction traceFolds)

/-- The two unit laws, graded exchange and associativity admit a common solution. -/
theorem coherentTensorators_nonempty_of_cylinder_duality (hs : ∀ A B C,
    symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) :
    (symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws).Nonempty :=
  symmetricLaws.coherentTensorators_nonempty sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
    boundaryGeometry.carrier.triangles
    boundaryGeometry.carrier.swap_invol hs (symmetricLaws.assocPentagon_of_pentagon
      boundaryGeometry.carrier.pentagon)
    (symmetricLaws.swapHexagon_of_hexagon boundaryGeometry.carrier.hexagon)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

namespace Wormholes.Bordisms.Diagrams

open TracePairingData

universe u v r a i
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms₂ : Bordisms.{u,v,r} Closed Obj} {cylinders₂ : bordisms₂.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders₂.Thermal} {conjugation : Conjugation cylinders₂}
  {boundaryOps : BoundaryOps.{i} (cylinders₂.ketBordisms ht conjugation)} {boundaryGeometry :
    boundaryOps.BoundaryGeometry.{a}}
  (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms₂.reflection} {traceFolds :
    bordisms₂.tracePairingData.TraceFolds}
  (sectors : SectorRepresentatives bordisms₂.tracePairingData partitionFunction traceFolds)

/-- The cylinder identity needed above is one of the bordism identities. -/
theorem coherentTensorators_nonempty :
    (Y.laws.coherentTensorators sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws).Nonempty :=
  Y.laws.coherentTensorators_nonempty_of_cylinder_duality boundaryGeometry sectors Y.dualityOnCylinderPairs

end Wormholes.Bordisms.Diagrams

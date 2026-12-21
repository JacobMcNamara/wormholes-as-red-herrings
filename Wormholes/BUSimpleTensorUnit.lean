module

public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUTensorUnitMultiplicity

/-!
# Simplicity of the tensor unit

The Hartle–Hawking object of the empty (d−1)-manifold is the image
of the identity on ∅, hence the tensor unit. The calculation for the ∅-sector then gives simplicity.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

theorem prepared_empty_eq_tensorUnit :
    prepared.{w} partitionFunction traceFolds spatial.empty = tensorUnit.{w} spatial partitionFunction
      traceFolds :=
  ofProjector_identity.{w} (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)

include cylinders in
theorem tensorUnit_simple : IsSector (tensorUnit.{w} spatial partitionFunction traceFolds) := by
  rw [← prepared_empty_eq_tensorUnit]
  exact prepared_empty_simple.{w} cylinders spatial partitionFunction traceFolds

end Wormholes.TracePairingData.CBU

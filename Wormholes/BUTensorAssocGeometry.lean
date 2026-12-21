module

public import Wormholes.BoundaryMultiplier
public import Wormholes.SectorDimension
public import Wormholes.KetNaturality

/-!
# Naturality of reassociation for bounded multipliers

A positive collar on the three outgoing components factors as the
tensor of their cylinders. The multipliers act separately on those
cylinders and the completed associator square applies with the remaining
bordism as an arbitrary input.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)
  {A B C V Y W : CBUvN bordisms partitionFunction traceFolds}

/-- The geometric associator is natural in all three arrows of the double commutant. -/
theorem vNTensorMap_assoc (f : A ⟶ B) (g : C ⟶ V) (a : Y ⟶ W) :
    symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
        (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f g) a ≫
        symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.assoc B.obj V.obj W.obj) =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.assoc A.obj C.obj Y.obj) ≫
        symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f
          (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
            symmetricLaws.coherent.gluing g a) := by
  have hfg := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing f.property g.property
  have hga := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing g.property a.property
  have hl := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing hfg a.property
  have hr := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing f.property hga
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext_on
    (bordisms.homKernel partitionFunction X (disjointUnion.obj (disjointUnion.obj A.obj C.obj)
      Y.obj)).dense_span_ket
  rintro _ ⟨x, rfl⟩
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.assoc B.obj V.obj W.obj)
      (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction
        (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction f.val g.val) a.val X
        (bordisms.ket partitionFunction x)) =
    symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction f.val
      (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction g.val a.val) X
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.assoc A.obj C.obj Y.obj)
        (bordisms.ket partitionFunction x))
  obtain ⟨t, ht, y, rfl⟩ := cylinders.cut x
  rw [← compose_ket partitionFunction traceFolds, symmetricLaws.coherent.cylinder _ _ t ht,
    symmetricLaws.coherent.cylinder _ _ t ht,
    ← disjointUnion.tensor_ket, ← disjointUnion.tensor_ket, multiplier_compose partitionFunction traceFolds hl,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing hfg a.property,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f.property g.property,
    BoundaryOps.KetBoundaryIsos.assoc_compose partitionFunction traceFolds symmetricLaws.coherent,
    BoundaryOps.KetBoundaryIsos.assoc_compose partitionFunction traceFolds symmetricLaws.coherent,
      multiplier_compose partitionFunction traceFolds hr,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f.property hga,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing g.property a.property]

end Wormholes.TracePairingData.CBU

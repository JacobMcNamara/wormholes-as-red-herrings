module

public import Wormholes.BoundaryMultiplier
public import Wormholes.SectorDimension
public import Wormholes.KetNaturality

/-!
# Naturality of the swap for bounded arrows

Cut a positive collar off each incoming test bordism. The collar splits
into a tensor, so the product multipliers act on its two legs. Naturality
for completed states then exchanges the legs in front of the arbitrary
remaining bordism. No tensor decomposition of the latter is needed.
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
  {A B C V : CBUvN bordisms partitionFunction traceFolds}

/-- The geometric swap is natural for the entire regular double commutant. -/
theorem vNTensorMap_swap (f : A ⟶ B) (g : C ⟶ V) :
    symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f g ≫
        symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.swap B.obj V.obj) =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.swap A.obj C.obj) ≫
        symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing g f := by
  have hfg := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing f.property g.property
  have hgf := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing g.property f.property
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction X (disjointUnion.obj A.obj
    C.obj)).dense_span_ket
  rintro _ ⟨x, rfl⟩
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.swap B.obj V.obj)
      (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction f.val g.val X
        (bordisms.ket partitionFunction x)) =
    symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction g.val f.val X
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.swap A.obj C.obj)
        (bordisms.ket partitionFunction x))
  obtain ⟨t, ht, y, rfl⟩ := cylinders.cut x
  rw [← compose_ket partitionFunction traceFolds, symmetricLaws.coherent.cylinder _ _ t
    ht, ← disjointUnion.tensor_ket,
    multiplier_compose partitionFunction traceFolds hfg,
      symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      f.property g.property, BoundaryOps.KetBoundaryIsos.swap_compose partitionFunction traceFolds
        symmetricLaws.coherent,
    BoundaryOps.KetBoundaryIsos.swap_compose partitionFunction traceFolds symmetricLaws.coherent,
      multiplier_compose partitionFunction traceFolds hgf,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing g.property f.property]

end Wormholes.TracePairingData.CBU

module

public import Wormholes.SlideCrossed

/-!
# Mixed amplitudes with independent source and negative blocks
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)
  {K : ProjectorImage bordisms partitionFunction traceFolds} (k : K.HSProjector)

def dualizedMorphism :
    (X ⟶ symmetricLaws.prod V J) ≃ (J ⟶ symmetricLaws.prod X (symmetricLaws.dualObj v)) where
  toFun f := imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput j v x f)
  invFun g := symmetricLaws.undoDualizeFirstOutput j v x (imageDagger partitionFunction traceFolds g)
  left_inv f := by simp only [imageDagger_invol, symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput]
  right_inv g := by simp only [symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput, imageDagger_invol]

theorem undoPartialTransposeBetween_dualizedMorphism (hc : symmetricLaws.DualityTensorIdentity v w)
    (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.undoPartialTransposeBetween y x w v (imageDagger partitionFunction traceFolds
      (symmetricLaws.dualizedMorphism y w j g) ≫ symmetricLaws.dualizedMorphism x v j f) =
      symmetricLaws.biCrossed w v j g f := by
  simp only [dualizedMorphism, Equiv.coe_fn_mk, imageDagger_invol,
    ← symmetricLaws.partialTransposeBetween_crossed y x w v j hc,
      symmetricLaws.undoPartialTransposeBetween_partialTransposeBetween]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

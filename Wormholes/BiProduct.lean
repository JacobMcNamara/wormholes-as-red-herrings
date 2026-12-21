module

public import Wormholes.BiClose
public import Wormholes.BiCrossed

/-!
# A product through an independent third dual factor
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

theorem undoDualizeFirstOutput_partialTransposeBetween (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w))
      v x (symmetricLaws.partialTransposeBetween x y v w p) =
      imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x w
        (symmetricLaws.prodHSProjector v y) (imageDagger partitionFunction traceFolds p)) ≫
        (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector w)).hom := by
  rw [partialTransposeBetween, symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput]

theorem biCloseOutside_product (p : symmetricLaws.prod V J ⟶ symmetricLaws.prod K X)
    (q : symmetricLaws.prod W J ⟶ symmetricLaws.prod K Y) :
    symmetricLaws.biCloseOutside x y v w k
      (symmetricLaws.dualizeFirstOutput j v (symmetricLaws.prodHSProjector k x)
        (imageDagger partitionFunction traceFolds p) ≫
        imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput j w
          (symmetricLaws.prodHSProjector k y) (imageDagger partitionFunction traceFolds q))) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTransposeBetween j x k v p) ≫
        symmetricLaws.partialTransposeBetween j y k w q := by
  have he := symmetricLaws.dualizeFirstOutput_partial (symmetricLaws.prodHSProjector x
    (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w)) k j
    (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
      v)) k j (symmetricLaws.partialTransposeBetween j x k v p))
    (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector
      w)) k j (symmetricLaws.partialTransposeBetween j y k w q))
  rw [symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput,
    symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput,
    symmetricLaws.undoDualizeFirstOutput_partialTransposeBetween,
    symmetricLaws.undoDualizeFirstOutput_partialTransposeBetween,
    imageDagger_comp, imageDagger_invol, ← symmetricLaws.assocIso_unitary] at he
  simpa only [biCloseOutside, Category.assoc] using he.symm

theorem partialTransposeBetween_product (hv : symmetricLaws.DualityTensorIdentity v k)
    (hw : symmetricLaws.DualityTensorIdentity w k)
    (hc : symmetricLaws.DualityTensorIdentity w v) (hs : symmetricLaws.BiSwapSquare v w k)
    (p : symmetricLaws.prod V J ⟶ symmetricLaws.prod K X) (q : symmetricLaws.prod W J ⟶ symmetricLaws.prod K Y) :
    symmetricLaws.partialTransposeBetween x y v w (symmetricLaws.biCloseInside x y v w k
      (symmetricLaws.biCrossed v w j (imageDagger partitionFunction traceFolds p)
        (imageDagger partitionFunction traceFolds q))) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTransposeBetween j x k v p) ≫
        symmetricLaws.partialTransposeBetween j y k w q := by
  rw [symmetricLaws.partialTransposeBetween_closeInside x y v w k hv hw hs,
    symmetricLaws.partialTransposeBetween_crossed (symmetricLaws.prodHSProjector k x)
      (symmetricLaws.prodHSProjector k y) v w j hc,
    symmetricLaws.biCloseOutside_product]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

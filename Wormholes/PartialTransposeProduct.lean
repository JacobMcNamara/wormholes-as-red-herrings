module

public import Wormholes.CloseInside
public import Wormholes.SwapPentagon

/-!
# Composition of partial transposes

Let p and q be morphisms out of V ⊔ J, and let P and Q be
their partial transposes. To compute Q ∘ P†, exchange the two
copies of V between 1_V ⊔ p† and 1_V ⊔ q, take one partial trace
and then take the partial transpose.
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
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)

theorem undoDualizeFirstOutput_partialTranspose (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v))
      v x (symmetricLaws.partialTranspose x y v p) =
      imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x v
        (symmetricLaws.prodHSProjector v y) (imageDagger partitionFunction traceFolds p)) ≫
        (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector v)).hom := by
  rw [partialTranspose, symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput]

theorem closeOutside_product (p : symmetricLaws.prod V J ⟶ symmetricLaws.prod V X)
    (q : symmetricLaws.prod V J ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.closeOutside x y v v
      (symmetricLaws.dualizeFirstOutput j v (symmetricLaws.prodHSProjector v x)
        (imageDagger partitionFunction traceFolds p) ≫
        imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput j v
          (symmetricLaws.prodHSProjector v y) (imageDagger partitionFunction traceFolds q))) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTranspose j x v p) ≫
        symmetricLaws.partialTranspose j y v q := by
  have he := symmetricLaws.dualizeFirstOutput_partial (symmetricLaws.prodHSProjector x
    (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)) v j
    (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
      v)) v j (symmetricLaws.partialTranspose j x v p))
    (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector
      v)) v j (symmetricLaws.partialTranspose j y v q))
  rw [symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput,
    symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput,
    symmetricLaws.undoDualizeFirstOutput_partialTranspose, symmetricLaws.undoDualizeFirstOutput_partialTranspose,
    imageDagger_comp, imageDagger_invol, ← symmetricLaws.assocIso_unitary] at he
  simpa only [closeOutside, Category.assoc] using he.symm

/-- Compute the composite of the adjoint of the partial transpose of p with the partial transpose of q. -/
theorem partialTranspose_product (hc : symmetricLaws.DualityTensorIdentity v v)
    (hs : symmetricLaws.SwapSquare v v)
    (p : symmetricLaws.prod V J ⟶ symmetricLaws.prod V X) (q : symmetricLaws.prod V J ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose x y v (symmetricLaws.closeInside x y v v
      (symmetricLaws.crossed v j (imageDagger partitionFunction traceFolds p)
        (imageDagger partitionFunction traceFolds q))) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTranspose j x v p) ≫
        symmetricLaws.partialTranspose j y v q := by
  rw [symmetricLaws.partialTranspose_closeInside x y v v hc hs,
    symmetricLaws.partialTranspose_crossed (symmetricLaws.prodHSProjector v x)
      (symmetricLaws.prodHSProjector v y) v j hc,
    symmetricLaws.closeOutside_product]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

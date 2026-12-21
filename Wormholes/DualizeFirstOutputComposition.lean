module

public import Wormholes.PartialTransposeProduct

/-!
# Precomposition by a partial transpose

For p ∶ V ⊔ X → V ⊔ Y and g ∶ Y → V ⊔ J, compose the two maps
X ⊔ V̄ → Y ⊔ V̄ → J obtained by duality. Equivalently, compose
p with 1_V ⊔ g, exchange the two copies of V, take a partial
trace and apply Frobenius reciprocity to the result.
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

theorem partialTranspose_dualizeFirstOutput (hc : symmetricLaws.DualityTensorIdentity v v)
    (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) (g : Y ⟶ symmetricLaws.prod V J) :
    symmetricLaws.partialTranspose x y v p ≫ symmetricLaws.dualizeFirstOutput j v y g =
      symmetricLaws.dualizeFirstOutput j v x (symmetricLaws.leftTrace x (symmetricLaws.prodHSProjector v j) v
        (p ≫ symmetricLaws.tensorMap (𝟙 V) g ≫ (symmetricLaws.headSwap v v j).hom)) := by
  rw [partialTranspose, symmetricLaws.dualizeFirstOutput_post, Category.assoc,
    ← symmetricLaws.dualizeFirstOutput_tensor y j v v hc g,
    symmetricLaws.dualizeFirstOutput_partial, imageDagger_invol]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

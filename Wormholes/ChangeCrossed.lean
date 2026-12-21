module

public import Wormholes.SlideCrossed

/-!
# Changing a tensor factor using r : K ⊗ J → O

For f : X → V ⊗ J and g : Y → W ⊗ O we compare the two ways
of applying r and r† to the final tensor factors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (v : V.HSProjector)
  {W J O : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector)
  {K : ProjectorImage bordisms partitionFunction traceFolds} (k : K.HSProjector)

/-- Tensor f with the identity on K and apply r to K ⊗ J. -/
def raiseFirstTo (r : symmetricLaws.prod K J ⟶ O) (f : X ⟶ symmetricLaws.prod V J) :
    symmetricLaws.prod K X ⟶ symmetricLaws.prod V O :=
  symmetricLaws.tensorMap (𝟙 K) f ≫ (symmetricLaws.headSwap k v j).hom ≫ symmetricLaws.tensorMap (𝟙 V) r

/-- Apply r† to O in the target of g, then exchange W and K. -/
def raiseSecondTo (r : symmetricLaws.prod K J ⟶ O) (g : Y ⟶ symmetricLaws.prod W O) :
    Y ⟶ symmetricLaws.prod (symmetricLaws.prod K W) J :=
  g ≫ symmetricLaws.tensorMap (𝟙 W) (imageDagger partitionFunction traceFolds r) ≫
    symmetricLaws.swapThenJoin j w k

theorem raiseFirst_daggerTo
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (r : symmetricLaws.prod K J ⟶ O) (f : X ⟶ symmetricLaws.prod V J) :
    imageDagger partitionFunction traceFolds (symmetricLaws.raiseFirstTo v j k r f) =
      symmetricLaws.tensorMap (𝟙 V) (imageDagger partitionFunction traceFolds r) ≫
        (symmetricLaws.headSwap v k j).hom ≫
        symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds f) := by
  simp only [raiseFirstTo, imageDagger_comp, ← symmetricLaws.headSwap_unitary,
    symmetricLaws.headSwap_inv _ _ _ hi, tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id, Category.assoc]

variable (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include h hi in
/-- The crossed product is unchanged when the contraction transfers the
new letter between its two tests and changes their common reference. -/
theorem biCrossed_raiseTo (r : symmetricLaws.prod K J ⟶ O)
    (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W O) :
    symmetricLaws.biCrossed w v o g (symmetricLaws.raiseFirstTo v j k r f) ≫ symmetricLaws.swapThenJoin x w k =
      symmetricLaws.biCrossed (symmetricLaws.prodHSProjector k w) v j (symmetricLaws.raiseSecondTo w j k r
        g) f := by
  rw [biCrossed, biCrossed, symmetricLaws.raiseFirst_daggerTo v j k hi,
    symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_inv _ _ _ hi, raiseSecondTo]
  simp only [symmetricLaws.leftTensor_comp, Category.assoc]
  rw [symmetricLaws.swapThenJoin_exchange_assoc j v w k unitorLaws h hi,
    ← symmetricLaws.swapThenJoin_natural (symmetricLaws.prodHSProjector v j) x w k]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W)
    (imageDagger partitionFunction traceFolds r))),
    symmetricLaws.headSwap_natural v w o (symmetricLaws.prodHSProjector k j)]
  simp only [Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

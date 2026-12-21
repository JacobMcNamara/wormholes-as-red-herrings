module

public import Wormholes.SlideExchange
public import Wormholes.BiCrossed

/-!
# Moving a tensor factor from one morphism to the other

For a morphism r ∶ K ⊔ J → J we can either apply r to the
J factor of the first morphism or apply r† to the corresponding
factor of the second. The symmetries put K in the required position.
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

/-- From f ∶ X → V ⊔ J obtain K ⊔ X → V ⊔ J using r. -/
def raiseFirst (r : symmetricLaws.prod K J ⟶ J) (f : X ⟶ symmetricLaws.prod V J) :
    symmetricLaws.prod K X ⟶ symmetricLaws.prod V J :=
  symmetricLaws.tensorMap (𝟙 K) f ≫ (symmetricLaws.headSwap k v j).hom ≫ symmetricLaws.tensorMap (𝟙 V) r

/-- From g ∶ Y → W ⊔ J obtain Y → (K ⊔ W) ⊔ J using r†. -/
def raiseSecond (r : symmetricLaws.prod K J ⟶ J) (g : Y ⟶ symmetricLaws.prod W J) :
    Y ⟶ symmetricLaws.prod (symmetricLaws.prod K W) J :=
  g ≫ symmetricLaws.tensorMap (𝟙 W) (imageDagger partitionFunction traceFolds r) ≫
    symmetricLaws.swapThenJoin j w k

theorem raiseFirst_dagger
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (r : symmetricLaws.prod K J ⟶ J) (f : X ⟶ symmetricLaws.prod V J) :
    imageDagger partitionFunction traceFolds (symmetricLaws.raiseFirst v j k r f) =
    symmetricLaws.tensorMap (𝟙 V) (imageDagger partitionFunction traceFolds r) ≫
      (symmetricLaws.headSwap v k j).hom ≫
      symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds f) := by
  simp only [raiseFirst, imageDagger_comp, ← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi,
    tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, Category.assoc]

variable (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include h hi in
theorem biCrossed_raise (r : symmetricLaws.prod K J ⟶ J)
    (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.biCrossed w v j g (symmetricLaws.raiseFirst v j k r f) ≫ symmetricLaws.swapThenJoin x w k =
      symmetricLaws.biCrossed (symmetricLaws.prodHSProjector k w) v j (symmetricLaws.raiseSecond w j k r g)
        f := by
  rw [biCrossed, biCrossed, symmetricLaws.raiseFirst_dagger v j k hi,
    symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_inv _ _ _ hi, raiseSecond]
  simp only [symmetricLaws.leftTensor_comp, Category.assoc]
  rw [symmetricLaws.swapThenJoin_exchange_assoc j v w k unitorLaws h hi, ← symmetricLaws.swapThenJoin_natural
    (symmetricLaws.prodHSProjector v j) x w k]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W)
    (imageDagger partitionFunction traceFolds r))),
    symmetricLaws.headSwap_natural v w j (symmetricLaws.prodHSProjector k j)]
  simp only [Category.assoc]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

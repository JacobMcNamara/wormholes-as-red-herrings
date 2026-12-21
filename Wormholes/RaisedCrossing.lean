module

public import Wormholes.ChangeCrossed

/-!
# Adding a common letter to both crossed amplitudes

Transfer the first added letter to the other amplitude. The exchanges
on that amplitude cancel, leaving a single spectator. Splitting the
remaining exchange then gives the two outside head swaps.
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
  {X Y V W J K : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector)
  (w : W.HSProjector) (j : J.HSProjector) (k : K.HSProjector)
  (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include hi in
theorem raiseSecondTo_raiseFirstTo (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.raiseSecondTo w j k (𝟙 _) (symmetricLaws.raiseFirstTo w j k (𝟙 _) g) =
      symmetricLaws.tensorMap (𝟙 K) g ≫ (symmetricLaws.assocIso k w j).inv := by
  rw [raiseSecondTo, raiseFirstTo, symmetricLaws.swapThenJoin_eq, ← symmetricLaws.headSwap_inv k w j hi]
  simp only [imageDagger_id, tensorMap, TensorData.PartialComposition.tensorHom_id,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem assocInv_last (f : Y ⟶ X) :
    (symmetricLaws.assocIso k w y).inv ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod K W)) f =
      symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.tensorMap (𝟙 W) f) ≫ (symmetricLaws.assocIso k w x).inv := by
  have hn := symmetricLaws.assocIso_natural k w y k w x (𝟙 K) (𝟙 W) f
  rw [TensorData.PartialComposition.tensorHom_id] at hn
  apply (cancel_mono (symmetricLaws.assocIso k w x).hom).mp
  rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

include h hi in
/-- Raising both amplitudes with an identity reference contributes the
identity on the new letter, up to the two endpoint exchanges. -/
theorem biCrossed_raiseBoth (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.biCrossed w v (symmetricLaws.prodHSProjector k j)
        (symmetricLaws.raiseFirstTo w j k (𝟙 _) g) (symmetricLaws.raiseFirstTo v j k (𝟙 _) f) =
      (symmetricLaws.headSwap k v y).inv ≫ symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.biCrossed w v j g f) ≫
        (symmetricLaws.headSwap k w x).hom := by
  apply (cancel_mono (symmetricLaws.headSwap k w x).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (symmetricLaws.assocIso k w x).inv).mp
  rw [Category.assoc, symmetricLaws.headSwap_inv k w x hi, ← symmetricLaws.swapThenJoin_eq,
    symmetricLaws.biCrossed_raiseTo x v w j (symmetricLaws.prodHSProjector k j) k unitorLaws h hi,
    symmetricLaws.raiseSecondTo_raiseFirstTo w j k hi]
  rw [biCrossed, biCrossed, symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_inv _ _ _ hi,
    symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_split_right j k w v unitorLaws h hi]
  simp only [symmetricLaws.leftTensor_comp, Category.assoc, symmetricLaws.leftTensor_cancel_inv_assoc]
  rw [symmetricLaws.assocInv_last x (symmetricLaws.prodHSProjector v j) w k,
    ← Category.assoc (symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 K) g)),
    symmetricLaws.headSwap_natural v k y (symmetricLaws.prodHSProjector w j), Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

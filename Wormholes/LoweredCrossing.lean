module

public import Wormholes.ChangeCrossed
public import Wormholes.PartialTraceSimple

/-!
# Closing the crossed product of two lowered amplitudes

When both amplitudes move the same reference letter to the output,
the two copies of that letter cross. The braid relation moves this
crossing to the front, where closing it contributes the head trace.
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
  (e : ℂ) (ht : symmetricLaws.PartialTraceOfSymmetry k e)

include h hi in
@[reassoc]
theorem headSwap_braid :
    (symmetricLaws.headSwap v w (symmetricLaws.prodHSProjector k x)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.headSwap v k x).hom ≫ (symmetricLaws.headSwap w k
          (symmetricLaws.prodHSProjector v x)).hom =
      symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap w k x).hom ≫
        (symmetricLaws.headSwap v k (symmetricLaws.prodHSProjector w x)).hom ≫ symmetricLaws.tensorMap (𝟙 K)
          (symmetricLaws.headSwap v w x).hom := by
  have hb := symmetricLaws.swapThenJoin_exchange x v w k unitorLaws h hi
  rw [symmetricLaws.swapThenJoin_eq, symmetricLaws.swapThenJoin_eq, symmetricLaws.headSwap_split_right x k
    w v unitorLaws h hi] at hb
  simp only [symmetricLaws.leftTensor_comp, Category.assoc, symmetricLaws.leftTensor_cancel_inv_assoc] at hb
  apply (cancel_mono (symmetricLaws.assocIso k w (symmetricLaws.prodHSProjector v x)).inv).mp
  simpa only [Category.assoc] using hb.symm

include h hi ht in
private theorem trace_interposed_swap
    (a : X ⟶ symmetricLaws.prod W (symmetricLaws.prod K J)) (b : symmetricLaws.prod W (symmetricLaws.prod K
      J) ⟶ Y) :
    symmetricLaws.leftTrace x y k (symmetricLaws.tensorMap (𝟙 K) a ≫
        (symmetricLaws.headSwap k w (symmetricLaws.prodHSProjector k j)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.headSwap k k j).inv ≫
        (symmetricLaws.headSwap w k (symmetricLaws.prodHSProjector k j)).hom ≫ symmetricLaws.tensorMap (𝟙 K) b) =
      e • (a ≫ b) := by
  have hn := symmetricLaws.leftTrace_natural (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector
    w j))
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector w j)) k x y
    (a ≫ (symmetricLaws.headSwap w k j).hom) (symmetricLaws.headSwap k k (symmetricLaws.prodHSProjector w j)).inv
    ((symmetricLaws.headSwap k w j).hom ≫ b)
  rw [ht, ← symmetricLaws.headSwap_inv w k j hi] at hn
  simp only [symmetricLaws.leftTensor_comp, Category.assoc, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id_assoc] at hn
  rw [symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_braid_assoc j k w k unitorLaws h hi]
  rw [symmetricLaws.headSwap_inv k k _ hi, symmetricLaws.headSwap_inv w k _ hi] at hn
  exact hn

include h hi in
private theorem raiseFirstSecond_dagger (f : X ⟶ symmetricLaws.prod V (symmetricLaws.prod K J)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.raiseFirstTo (symmetricLaws.prodHSProjector k
      v) j k (𝟙 _)
        (symmetricLaws.raiseSecondTo v j k (𝟙 _) f)) =
      (symmetricLaws.assocIso k v (symmetricLaws.prodHSProjector k j)).hom ≫
        symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.headSwap v k j).hom ≫
        (symmetricLaws.headSwap k k (symmetricLaws.prodHSProjector v j)).inv ≫
        symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.headSwap k v j).hom ≫ symmetricLaws.tensorMap (𝟙 K)
          (imageDagger partitionFunction traceFolds f) := by
  rw [symmetricLaws.raiseFirst_daggerTo (symmetricLaws.prodHSProjector k v) j k hi, h.split k v k j,
    raiseSecondTo, symmetricLaws.swapThenJoin_eq, symmetricLaws.headSwap_inv k k _ hi]
  simp only [imageDagger_comp, imageDagger_invol, imageDagger_id,
    ← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.assocIso_unitary,
    tensorMap, TensorData.PartialComposition.tensorHom_id, Category.id_comp]
  simp only [← symmetricLaws.assocIso_unitary, symmetricLaws.leftTensor_comp, Category.assoc,
    symmetricLaws.leftTensor_cancel_inv_assoc]

include h hi ht in
/-- Closing the added letter in a pair of lowered amplitudes multiplies
the original crossing by the head trace of the letter. -/
theorem biCrossed_lowerBoth (f : X ⟶ symmetricLaws.prod V (symmetricLaws.prod K J)) (g : Y ⟶
    symmetricLaws.prod W (symmetricLaws.prod K J)) :
    symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v y) (symmetricLaws.prodHSProjector w x) k
        ((symmetricLaws.assocIso k v y).inv ≫
          symmetricLaws.biCrossed (symmetricLaws.prodHSProjector k w) (symmetricLaws.prodHSProjector k v) j
            (symmetricLaws.raiseSecondTo w j k (𝟙 _) g) (symmetricLaws.raiseSecondTo v j k (𝟙 _) f) ≫
          (symmetricLaws.assocIso k w x).hom) =
      e • symmetricLaws.biCrossed w v (symmetricLaws.prodHSProjector k j) g f := by
  let a := symmetricLaws.tensorMap (𝟙 V) g ≫ (symmetricLaws.headSwap v w (symmetricLaws.prodHSProjector k
    j)).hom ≫
    symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.headSwap v k j).hom
  let b := symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.headSwap k v j).hom ≫ symmetricLaws.tensorMap (𝟙 W)
    (imageDagger partitionFunction traceFolds f)
  have hab : a ≫ b = symmetricLaws.biCrossed w v (symmetricLaws.prodHSProjector k j) g f := by
    simp only [a, b, biCrossed, symmetricLaws.headSwap_inv w v _ hi, ← symmetricLaws.headSwap_inv v k j hi,
      Category.assoc, symmetricLaws.leftTensor_cancel_assoc]
  have he := symmetricLaws.trace_interposed_swap (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector w x) w
    (symmetricLaws.prodHSProjector v j) k unitorLaws h hi e ht a b
  rw [hab] at he
  refine Eq.trans ?_ he
  apply congrArg (symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector w x) k)
  have hn := symmetricLaws.assocIso_natural k v y k v (symmetricLaws.prodHSProjector w
    (symmetricLaws.prodHSProjector k j))
    (𝟙 K) (𝟙 V) g
  rw [TensorData.PartialComposition.tensorHom_id] at hn
  rw [← symmetricLaws.biCrossed_raiseTo x (symmetricLaws.prodHSProjector k v) w j
    (symmetricLaws.prodHSProjector k j) k unitorLaws h hi,
    symmetricLaws.swapThenJoin_eq, biCrossed, symmetricLaws.raiseFirstSecond_dagger v j k unitorLaws h hi,
    symmetricLaws.headSwap_inv w (symmetricLaws.prodHSProjector k v) _ hi,
      h.split k v w (symmetricLaws.prodHSProjector k j)]
  simp only [a, b, symmetricLaws.leftTensor_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    symmetricLaws.leftTensor_cancel_inv_assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod K V)) g), hn,
    Category.assoc (symmetricLaws.assocIso k v y).hom, Iso.inv_hom_id_assoc]
  rw [symmetricLaws.headSwap_natural w k (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector k j)) x,
    ← Category.assoc (symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.tensorMap (𝟙 K)
      (symmetricLaws.headSwap k v j).hom)),
    symmetricLaws.headSwap_natural w k (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector v j))
      (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector k j)),
    ← Category.assoc (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.tensorMap (𝟙 W)
      (symmetricLaws.headSwap v k j).hom)),
    symmetricLaws.headSwap_natural k w (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector k j))
      (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector v j))]
  simp only [Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

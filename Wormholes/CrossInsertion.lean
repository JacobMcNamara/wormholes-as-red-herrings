module

public import Wormholes.SlideExchange

/-!
# Exchange of insertions on independent factors

The head swap moves the two reference factors past one another. Naturality
then separates the two insertion arrows into their own tensor factors.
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
  {X X' Y Y' I K : ProjectorImage bordisms partitionFunction traceFolds}

/-- Independent insertions into the two factors commute after the exchange
of the two leading reference objects. -/
theorem cross_insertion (x : X.HSProjector) (x' : X'.HSProjector) (y : Y.HSProjector)
    (y' : Y'.HSProjector) (i : I.HSProjector) (k : K.HSProjector)
    (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds) unitorLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (f : symmetricLaws.prod I X ⟶ X') (g : symmetricLaws.prod K Y ⟶ Y') :
    (symmetricLaws.headSwap k i (symmetricLaws.prodHSProjector x y)).hom ≫
      symmetricLaws.tensorMap (𝟙 I) ((symmetricLaws.headSwap k x y).hom ≫ symmetricLaws.tensorMap (𝟙 X) g) ≫
        (symmetricLaws.assocIso i x y').inv ≫ symmetricLaws.tensorMap f (𝟙 Y') =
    symmetricLaws.tensorMap (𝟙 K) ((symmetricLaws.assocIso i x y).inv ≫ symmetricLaws.tensorMap f (𝟙 Y)) ≫
      (symmetricLaws.headSwap k x' y).hom ≫ symmetricLaws.tensorMap (𝟙 X') g := by
  have ha : symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.tensorMap (𝟙 X) g) ≫
        (symmetricLaws.assocIso i x y').inv ≫ symmetricLaws.tensorMap f (𝟙 Y') =
      (symmetricLaws.assocIso i x (symmetricLaws.prodHSProjector k y)).inv ≫
        symmetricLaws.tensorMap f (𝟙 (symmetricLaws.prod K Y)) ≫ symmetricLaws.tensorMap (𝟙 X') g := by
    have hn := symmetricLaws.assocIso_natural i x (symmetricLaws.prodHSProjector k y) i x y' (𝟙 I) (𝟙 X) g
    rw [TensorData.PartialComposition.tensorHom_id] at hn
    apply (cancel_epi (symmetricLaws.assocIso i x (symmetricLaws.prodHSProjector k y)).hom).mp
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp,
      Category.comp_id]
  simp only [symmetricLaws.leftTensor_comp, Category.assoc]
  rw [symmetricLaws.headSwap_second_assoc y k (symmetricLaws.prodHSProjector i x) x' f,
    symmetricLaws.headSwap_split_right y i x k unitorLaws h hi, ha]
  simp only [Category.assoc, symmetricLaws.leftTensor_cancel_inv_assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

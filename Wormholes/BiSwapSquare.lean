module

public import Wormholes.SwapPentagon

/-!
# A swap square with an independent trailing dual

The pentagon allows either leading sector to be exchanged while an
unrelated dual sector is reassociated on the right.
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
  {V W K X : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (w : W.HSProjector) (k : K.HSProjector) (x : X.HSProjector)

/-- The swap of `K` and `V` commutes with reassociation of the trailing dual of `W`. -/
def BiSwapSquare : Prop :=
  ∀ {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    (symmetricLaws.assocIso k (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector w)).inv ≫
      symmetricLaws.tensorMap (symmetricLaws.headSwap k v y).hom (𝟙 (symmetricLaws.dualObj w)) ≫
        (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector k y) (symmetricLaws.dualHSProjector w)).hom =
    symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector w)).hom ≫
      (symmetricLaws.headSwap k v (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w))).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso k y (symmetricLaws.dualHSProjector w)).inv

theorem biSwapSquare_of_pentagon (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)) :
    symmetricLaws.BiSwapSquare v w k := by
  intro Y y
  have ht {A B C : ProjectorImage bordisms partitionFunction traceFolds} (f : A ⟶ B) (g : B ⟶ C) :
      symmetricLaws.tensorMap (f ≫ g) (𝟙 (symmetricLaws.dualObj w)) =
        symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj w)) ≫ symmetricLaws.tensorMap g (𝟙
          (symmetricLaws.dualObj w)) := by
    simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
      partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f (𝟙 (symmetricLaws.dualObj w)) g (𝟙 (symmetricLaws.dualObj w))
  have hn := symmetricLaws.assocIso_natural (symmetricLaws.prodHSProjector k v) y
    (symmetricLaws.dualHSProjector w)
    (symmetricLaws.prodHSProjector v k) y (symmetricLaws.dualHSProjector w) (symmetricLaws.swapIso k v).hom (𝟙 Y)
    (𝟙 (symmetricLaws.dualObj w))
  simp only [TensorData.PartialComposition.tensorHom_id] at hn
  simp only [symmetricLaws.headSwap_hom, ht, Category.assoc]
  rw [symmetricLaws.assocPentagon_left_assoc k v y (symmetricLaws.dualHSProjector w) hp,
    symmetricLaws.assocPentagon_right v k y (symmetricLaws.dualHSProjector w) hp]
  rw [← Category.assoc
    (symmetricLaws.tensorMap (symmetricLaws.tensorMap (symmetricLaws.swapIso k v).hom (𝟙 Y))
      (𝟙 (symmetricLaws.dualObj w))), hn]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The reversed head swap is the inverse under the geometric inverse law. -/
theorem headSwap_inv
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) :
    (symmetricLaws.headSwap v w x).inv = (symmetricLaws.headSwap w v x).hom := by
  apply (cancel_epi (symmetricLaws.headSwap v w x).hom).mp
  rw [Iso.hom_inv_id, symmetricLaws.headSwap_invol v w x hi]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

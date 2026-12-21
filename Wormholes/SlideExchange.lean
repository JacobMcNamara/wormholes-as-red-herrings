module

public import Wormholes.HeadHexagon
public import Wormholes.SweepSplit

/-!
# Moving an exchanged pair across a third factor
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

@[reassoc] theorem headSwap_second (f : W ⟶ K) :
    symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap f (𝟙 X)) ≫ (symmetricLaws.headSwap v k x).hom =
      (symmetricLaws.headSwap v w x).hom ≫ symmetricLaws.tensorMap f (𝟙 (symmetricLaws.prod V X)) := by
  have hl := symmetricLaws.assocIso_natural v w x v k x (𝟙 V) f (𝟙 X)
  have hr := symmetricLaws.assocIso_natural w v x k v x f (𝟙 V) (𝟙 X)
  rw [TensorData.PartialComposition.tensorHom_id] at hr
  rw [symmetricLaws.headSwap_hom, symmetricLaws.headSwap_hom]
  apply (cancel_epi (symmetricLaws.assocIso v w x).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [tensorMap, ← hr]
  rw [← Category.assoc, ← Category.assoc, ← TensorData.PartialComposition.tensorHom_comp,
    ← TensorData.PartialComposition.tensorHom_comp, symmetricLaws.swapIso_natural v w v k (𝟙 V) f]

def swapThenJoin : symmetricLaws.prod W (symmetricLaws.prod K X) ⟶ symmetricLaws.prod (symmetricLaws.prod K
    W) X :=
  (symmetricLaws.assocIso w k x).inv ≫ symmetricLaws.tensorMap (symmetricLaws.swapIso w k).hom (𝟙 X)

theorem swapThenJoin_eq :
    symmetricLaws.swapThenJoin x w k =
      (symmetricLaws.headSwap w k x).hom ≫ (symmetricLaws.assocIso k w x).inv := by
  simp only [swapThenJoin, symmetricLaws.headSwap_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem swapThenJoin_natural (f : X ⟶ Y) :
    symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.tensorMap (𝟙 K) f) ≫ symmetricLaws.swapThenJoin y w k =
      symmetricLaws.swapThenJoin x w k ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod K W)) f := by
  rw [symmetricLaws.swapThenJoin_eq, symmetricLaws.swapThenJoin_eq, ← Category.assoc,
    symmetricLaws.headSwap_natural w k x y]
  have hl := symmetricLaws.assocIso_natural k w x k w y (𝟙 K) (𝟙 W) f
  rw [TensorData.PartialComposition.tensorHom_id] at hl
  apply (cancel_mono (symmetricLaws.assocIso k w y).hom).1
  simp only [tensorMap, Category.assoc, hl, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include h hi in
@[reassoc] theorem swapThenJoin_exchange :
    symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.swapThenJoin x w k) ≫
      (symmetricLaws.headSwap v (symmetricLaws.prodHSProjector k w) x).hom =
    (symmetricLaws.headSwap v w (symmetricLaws.prodHSProjector k x)).hom ≫
      symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.headSwap v k x).hom ≫ symmetricLaws.swapThenJoin
        (symmetricLaws.prodHSProjector v x) w k := by
  simp only [swapThenJoin, symmetricLaws.leftTensor_comp, Category.assoc]
  rw [symmetricLaws.headSwap_second x v (symmetricLaws.prodHSProjector w k) (symmetricLaws.prodHSProjector k w),
    symmetricLaws.headSwap_split_right x w k v unitorLaws h hi]
  simp only [Category.assoc, symmetricLaws.leftTensor_cancel_inv_assoc]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

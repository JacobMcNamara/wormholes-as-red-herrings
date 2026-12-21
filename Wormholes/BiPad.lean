module

public import Wormholes.PartialTransposeBetween
public import Wormholes.BiSwapSquare

/-!
# Inserting an extra factor between two different rotating factors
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

def biPadInside (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.prod W (symmetricLaws.prod K X) ⟶ symmetricLaws.prod V (symmetricLaws.prod K Y) :=
  (symmetricLaws.headSwap k w x).inv ≫ symmetricLaws.tensorMap (𝟙 K) p ≫ (symmetricLaws.headSwap k v y).hom

theorem biPadInside_dagger (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.biPadInside x y v w k p) =
      symmetricLaws.biPadInside y x w v k (imageDagger partitionFunction traceFolds p) := by
  simp only [biPadInside, symmetricLaws.headSwap_unitary, imageDagger_comp, tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_invol,
    Category.assoc]

theorem dualizeFirstOutput_biInside (hc : symmetricLaws.DualityTensorIdentity v k)
    (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector k y) v (symmetricLaws.prodHSProjector w
      (symmetricLaws.prodHSProjector k x))
      (symmetricLaws.biPadInside x y v w k p) =
      symmetricLaws.tensorMap (symmetricLaws.headSwap k w x).inv (𝟙 (symmetricLaws.dualObj v)) ≫
        (symmetricLaws.assocIso k (symmetricLaws.prodHSProjector w x) (symmetricLaws.dualHSProjector v)).hom ≫
          symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.dualizeFirstOutput y v (symmetricLaws.prodHSProjector
            w x) p) := by
  rw [biPadInside, ← symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector k y) v
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector w x)),
    symmetricLaws.dualizeFirstOutput_tensor (symmetricLaws.prodHSProjector w x) y v k hc p]

theorem biInside_dagger_duality (hc : symmetricLaws.DualityTensorIdentity w k)
    (hs : symmetricLaws.BiSwapSquare v w k)
    (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector
      k x) w (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector k y))
      (imageDagger partitionFunction traceFolds (symmetricLaws.biPadInside x y v w k p))) ≫
        (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector k y) (symmetricLaws.dualHSProjector w)).hom =
    (symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput
      x w (symmetricLaws.prodHSProjector v y)
        (imageDagger partitionFunction traceFolds p)) ≫ (symmetricLaws.assocIso v y
          (symmetricLaws.dualHSProjector w)).hom) ≫
      (symmetricLaws.headSwap k v (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w))).hom) ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso k y (symmetricLaws.dualHSProjector w)).inv := by
  rw [symmetricLaws.biPadInside_dagger, symmetricLaws.dualizeFirstOutput_biInside y x w v k hc, imageDagger_comp,
    imageDagger_comp, ← symmetricLaws.assocIso_unitary, Category.assoc, Category.assoc]
  have he : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (symmetricLaws.headSwap k v
    y).inv (𝟙 (symmetricLaws.dualObj w))) =
      symmetricLaws.tensorMap (symmetricLaws.headSwap k v y).hom (𝟙 (symmetricLaws.dualObj w)) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
      symmetricLaws.headSwap_unitary, imageDagger_invol]
  rw [he, hs y]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
    Category.assoc]
  rw [← Category.assoc, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

theorem partialTransposeBetween_padInside (hv : symmetricLaws.DualityTensorIdentity v k)
    (hw : symmetricLaws.DualityTensorIdentity w k)
    (hs : symmetricLaws.BiSwapSquare v w k) (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween (symmetricLaws.prodHSProjector k x)
      (symmetricLaws.prodHSProjector k y) v w (symmetricLaws.biPadInside x y v w k p) =
      (symmetricLaws.assocIso k x (symmetricLaws.dualHSProjector v)).hom ≫
        symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.partialTransposeBetween x y v w p) ≫
          (symmetricLaws.assocIso k y (symmetricLaws.dualHSProjector w)).inv := by
  rw [partialTransposeBetween, symmetricLaws.biInside_dagger_duality x y v w k hw hs
    p, ← symmetricLaws.dualizeFirstOutput_post
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w))),
      symmetricLaws.dualizeFirstOutput_tensor x _ v k hv,
    Category.assoc]
  rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

module

public import Wormholes.PartialTransposeSymmetry

/-!
# Inserting a spectator inside a crossing

Insert W immediately after the factor V which is being moved.
After moving V on both ends, the new factor W is the leading one.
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

def padInside (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.prod V (symmetricLaws.prod W X) ⟶ symmetricLaws.prod V (symmetricLaws.prod W Y) :=
  (symmetricLaws.headSwap w v x).inv ≫ symmetricLaws.tensorMap (𝟙 W) p ≫ (symmetricLaws.headSwap w v y).hom

theorem padInside_dagger (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.padInside x y v w p) =
      symmetricLaws.padInside y x v w (imageDagger partitionFunction traceFolds p) := by
  simp only [padInside, symmetricLaws.headSwap_unitary, imageDagger_comp, tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_invol,
    Category.assoc]

theorem dualizeFirstOutput_inside (hc : symmetricLaws.DualityTensorIdentity v w) (p : symmetricLaws.prod V X ⟶
    symmetricLaws.prod V Y) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector w y) v (symmetricLaws.prodHSProjector v
      (symmetricLaws.prodHSProjector w x))
      (symmetricLaws.padInside x y v w p) =
      symmetricLaws.tensorMap (symmetricLaws.headSwap w v x).inv (𝟙 (symmetricLaws.dualObj v)) ≫
        (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector v x) (symmetricLaws.dualHSProjector v)).hom ≫
          symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.dualizeFirstOutput y v (symmetricLaws.prodHSProjector
            v x) p) := by
  rw [padInside, ← symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector w y) v
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector v x)),
    symmetricLaws.dualizeFirstOutput_tensor (symmetricLaws.prodHSProjector v x) y v w hc p]

theorem inside_dagger_duality (hc : symmetricLaws.DualityTensorIdentity v w) (hs : symmetricLaws.SwapSquare v w)
    (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector
      w x) v (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector w y))
      (imageDagger partitionFunction traceFolds (symmetricLaws.padInside x y v w p))) ≫
        (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector w y) (symmetricLaws.dualHSProjector v)).hom =
    (symmetricLaws.tensorMap (𝟙 W) (imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput
      x v (symmetricLaws.prodHSProjector v y)
        (imageDagger partitionFunction traceFolds p)) ≫ (symmetricLaws.assocIso v y
          (symmetricLaws.dualHSProjector v)).hom) ≫
      (symmetricLaws.headSwap w v (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v))).hom) ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso w y (symmetricLaws.dualHSProjector v)).inv := by
  rw [symmetricLaws.padInside_dagger, symmetricLaws.dualizeFirstOutput_inside y x v w hc, imageDagger_comp,
    imageDagger_comp, ← symmetricLaws.assocIso_unitary, Category.assoc, Category.assoc]
  have he : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (symmetricLaws.headSwap w v
    y).inv (𝟙 (symmetricLaws.dualObj v))) =
      symmetricLaws.tensorMap (symmetricLaws.headSwap w v y).hom (𝟙 (symmetricLaws.dualObj v)) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
      symmetricLaws.headSwap_unitary, imageDagger_invol]
  rw [he, hs y]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
    Category.assoc]
  rw [← Category.assoc, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

theorem partialTranspose_padInside (hc : symmetricLaws.DualityTensorIdentity v w)
    (hs : symmetricLaws.SwapSquare v w)
    (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose (symmetricLaws.prodHSProjector w x) (symmetricLaws.prodHSProjector w y) v
      (symmetricLaws.padInside x y v w p) =
      (symmetricLaws.assocIso w x (symmetricLaws.dualHSProjector v)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.partialTranspose x y v p) ≫
          (symmetricLaws.assocIso w y (symmetricLaws.dualHSProjector v)).inv := by
  rw [partialTranspose, symmetricLaws.inside_dagger_duality x y v w hc hs
    p, ← symmetricLaws.dualizeFirstOutput_post
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v))),
      symmetricLaws.dualizeFirstOutput_tensor x _ v w hc,
    Category.assoc]
  rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

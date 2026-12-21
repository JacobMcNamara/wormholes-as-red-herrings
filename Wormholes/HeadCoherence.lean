module

public import Wormholes.BiSwapSquare

/-!
# Splitting a product before exchanging it with a third factor

The unit and splitting identities are explicit source obligations.
The inverse law gives the versions with the product on the right.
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

structure HeadCoherence (unitorLaws : boundaryOps.UnitorLaws) : Prop where
  unit : ∀ {V X : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector) (x : X.HSProjector),
    (symmetricLaws.headSwap (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) v x).hom =
      (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector v x) unitorLaws).inv ≫ symmetricLaws.tensorMap
        (𝟙 V) (symmetricLaws.unitLIso x unitorLaws).hom
  split : ∀ {V W K X : ProjectorImage bordisms partitionFunction traceFolds}
    (v : V.HSProjector) (w : W.HSProjector) (k : K.HSProjector) (x : X.HSProjector),
    (symmetricLaws.headSwap (symmetricLaws.prodHSProjector v w) k x).hom =
      (symmetricLaws.assocIso v w (symmetricLaws.prodHSProjector k x)).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap w k x).hom ≫
          (symmetricLaws.headSwap v k (symmetricLaws.prodHSProjector w x)).hom ≫
            symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso v w x).inv

variable (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
include h hi

theorem headSwap_empty_right :
    (symmetricLaws.headSwap v (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) x).hom =
      symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.unitLIso x unitorLaws).inv ≫
        (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector v x) unitorLaws).hom := by
  rw [← symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_unitary, h.unit, imageDagger_comp]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
    symmetricLaws.unitLIso_unitary, imageDagger_invol]

theorem headSwap_split_right :
    (symmetricLaws.headSwap k (symmetricLaws.prodHSProjector v w) x).hom =
      symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso v w x).hom ≫
        (symmetricLaws.headSwap k v (symmetricLaws.prodHSProjector w x)).hom ≫
          symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap k w x).hom ≫
            (symmetricLaws.assocIso v w (symmetricLaws.prodHSProjector k x)).inv := by
  rw [← symmetricLaws.headSwap_inv _ _ _ hi, symmetricLaws.headSwap_unitary, h.split,
    imageDagger_comp, imageDagger_comp, imageDagger_comp,
    ← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi]
  have he : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 V)
    (symmetricLaws.headSwap w k x).hom) =
      symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap k w x).hom := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
      ← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi]
  rw [he]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
    symmetricLaws.assocIso_unitary, imageDagger_invol, Category.assoc]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

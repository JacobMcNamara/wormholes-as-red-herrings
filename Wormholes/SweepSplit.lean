module

public import Wormholes.BlockSweep

/-!
# Exchange a product in the presence of maps on the remaining factor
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

variable (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)

@[reassoc] theorem leftTensor_cancel_inv (e : X ≅ Y) :
    symmetricLaws.tensorMap (𝟙 V) e.inv ≫ symmetricLaws.tensorMap (𝟙 V) e.hom = 𝟙 (symmetricLaws.prod V Y) :=
  symmetricLaws.leftTensor_cancel e.symm

include h in
@[reassoc] theorem sweep_split (f : Y ⟶ symmetricLaws.prod K X) (g : symmetricLaws.prod W X ⟶ J) :
    (symmetricLaws.assocIso v w y).inv ≫
      symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f ≫
        (symmetricLaws.headSwap (symmetricLaws.prodHSProjector v w) k x).hom ≫
          symmetricLaws.tensorMap (𝟙 K) ((symmetricLaws.assocIso v w x).hom ≫ symmetricLaws.tensorMap (𝟙 V) g) =
    symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f ≫
      (symmetricLaws.headSwap w k x).hom ≫ symmetricLaws.tensorMap (𝟙 K) g) ≫
        (symmetricLaws.headSwap v k j).hom := by
  have hn : symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f ≫ (symmetricLaws.assocIso v w
    (symmetricLaws.prodHSProjector k x)).hom =
      (symmetricLaws.assocIso v w y).hom ≫ symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f) := by
    have he := symmetricLaws.assocIso_natural v w y v w (symmetricLaws.prodHSProjector k x) (𝟙 V) (𝟙 W) f
    rw [TensorData.PartialComposition.tensorHom_id] at he
    exact he
  rw [h.split]
  simp only [symmetricLaws.leftTensor_comp, Category.assoc, symmetricLaws.leftTensor_cancel_inv_assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f), hn,
    symmetricLaws.headSwap_natural v k (symmetricLaws.prodHSProjector w x) j g]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

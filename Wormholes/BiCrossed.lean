module

public import Wormholes.PartialTransposeBetween

/-!
# Crossed products with unrelated factors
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

def biCrossed (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y :=
  symmetricLaws.tensorMap (𝟙 W) f ≫ (symmetricLaws.headSwap v w j).inv ≫ symmetricLaws.tensorMap (𝟙 V)
    (imageDagger partitionFunction traceFolds g)

theorem biCrossed_dagger (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    imageDagger partitionFunction traceFolds (symmetricLaws.biCrossed v w j f g) =
      (symmetricLaws.tensorMap (𝟙 V) g ≫ (symmetricLaws.headSwap v w j).hom) ≫
        symmetricLaws.tensorMap (𝟙 W) (imageDagger partitionFunction traceFolds f) := by
  simp only [biCrossed, symmetricLaws.headSwap_unitary, imageDagger_comp, tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_invol,
    Category.assoc]

theorem partialTransposeBetween_crossed (hc : symmetricLaws.DualityTensorIdentity w v)
    (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod W J) :
    symmetricLaws.partialTransposeBetween x y v w (symmetricLaws.biCrossed v w j f g) =
      symmetricLaws.dualizeFirstOutput j v x f ≫ imageDagger partitionFunction traceFolds
        (symmetricLaws.dualizeFirstOutput j w y g) := by
  rw [partialTransposeBetween, symmetricLaws.biCrossed_dagger, ← symmetricLaws.dualizeFirstOutput_post
    (symmetricLaws.prodHSProjector v j) x,
    symmetricLaws.dualizeFirstOutput_tensor y j w v hc g, imageDagger_comp, imageDagger_invol,
    imageDagger_comp, ← symmetricLaws.assocIso_unitary, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, symmetricLaws.dualizeFirstOutput_post j (symmetricLaws.prodHSProjector y
      (symmetricLaws.dualHSProjector w))]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

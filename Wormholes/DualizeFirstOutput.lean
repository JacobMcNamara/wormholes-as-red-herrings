module

public import Wormholes.PartialTrace

/-!
# Frobenius reciprocity on the first tensor factor

For f ∶ X → V ⊔ Y exchange V with Y and use the duality of §8.2.
We obtain X ⊔ V̄ → Y. We prove naturality in X and Y and compute
the partial trace over V of a product of two morphisms using
this identification.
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

variable {D' : ProjectorImage bordisms partitionFunction traceFolds} (d : D'.HSProjector)

def dualizeFirstOutput (f : D' ⟶ symmetricLaws.prod V Y) : symmetricLaws.prod D' (symmetricLaws.dualObj v) ⟶ Y :=
  symmetricLaws.dualizeRightOutputEquiv d y v (f ≫ (symmetricLaws.swapIso v y).hom)

theorem dualizeFirstOutput_counit (f : D' ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.dualizeFirstOutput y v d f =
      symmetricLaws.tensorMap (f ≫ (symmetricLaws.swapIso v y).hom) (𝟙 (symmetricLaws.dualObj v)) ≫
        symmetricLaws.rightDualityCounit y v := by
  have he := symmetricLaws.dualizeRightOutputEquiv_natural (symmetricLaws.prodHSProjector y v) y v d y
    (f ≫ (symmetricLaws.swapIso v y).hom) (𝟙 _) (𝟙 _) (𝟙 V)
  simpa only [dualizeFirstOutput, rightDualityCounit, symmetricLaws.dualEndHom_id, tensorMap,
    TensorData.PartialComposition.tensorHom_id,
    Category.comp_id, Category.id_comp] using he

theorem dualizeFirstOutput_pre {A' : ProjectorImage bordisms partitionFunction traceFolds} (a' : A'.HSProjector)
    (a : A' ⟶ D') (f : D' ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.tensorMap a (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.dualizeFirstOutput y v d f =
      symmetricLaws.dualizeFirstOutput y v a' (a ≫ f) := by
  rw [symmetricLaws.dualizeFirstOutput_counit, symmetricLaws.dualizeFirstOutput_counit,
    Category.assoc, ← Category.assoc]
  unfold tensorMap
  rw [← TensorData.PartialComposition.tensorHom_comp, Category.comp_id]

theorem dualizeFirstOutput_post (f : D' ⟶ symmetricLaws.prod V X) (a : X ⟶ Y) :
    symmetricLaws.dualizeFirstOutput x v d f ≫ a = symmetricLaws.dualizeFirstOutput y v d (f ≫
      symmetricLaws.tensorMap (𝟙 V) a) := by
  have he := symmetricLaws.dualizeRightOutputEquiv_natural d x v d y (𝟙 _) (f ≫ (symmetricLaws.swapIso v x).hom)
    a (𝟙 V)
  have he' : symmetricLaws.dualizeRightOutputEquiv d y v ((f ≫ (symmetricLaws.swapIso v x).hom) ≫
    symmetricLaws.tensorMap a (𝟙 V)) =
      symmetricLaws.dualizeFirstOutput x v d f ≫ a := by
    simpa only [dualizeFirstOutput, symmetricLaws.dualEndHom_id, tensorMap,
      TensorData.PartialComposition.tensorHom_id,
      Category.id_comp] using he
  have hswap : symmetricLaws.tensorMap (𝟙 V) a ≫ (symmetricLaws.swapIso v y).hom =
      (symmetricLaws.swapIso v x).hom ≫ symmetricLaws.tensorMap a (𝟙 V) := symmetricLaws.swapIso_natural v
        x v y _ _
  rw [← he', dualizeFirstOutput, Category.assoc, Category.assoc, hswap]

theorem dualizeFirstOutput_partial (f : D' ⟶ symmetricLaws.prod V X) (g : D' ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x v d f) ≫
      symmetricLaws.dualizeFirstOutput y v d g =
      symmetricLaws.leftTrace x y v (imageDagger partitionFunction traceFolds f ≫ g) := by
  change _ = symmetricLaws.rightTrace x y v
    ((symmetricLaws.swapIso v x).inv ≫ (imageDagger partitionFunction traceFolds f ≫ g) ≫
      (symmetricLaws.swapIso v y).hom)
  rw [symmetricLaws.dualizeFirstOutput_counit, symmetricLaws.dualizeFirstOutput_counit,
    symmetricLaws.rightTrace_counit, imageDagger_comp]
  unfold tensorMap
  rw [TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_comp,
    ← symmetricLaws.swapIso_unitary, Category.assoc, ← Category.assoc
      (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing _ _),
    ← TensorData.PartialComposition.tensorHom_comp, Category.comp_id]
  simp only [Category.assoc]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

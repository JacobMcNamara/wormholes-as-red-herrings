module

public import Wormholes.PartialTranspose
public import Wormholes.DualizeFirstOutputTensor

/-!
# Partial transpose of a composite involving the symmetry

For f ∶ X → V ⊔ J and g ∶ Y → V ⊔ J, apply 1_V ⊔ f, exchange
the two copies of V and apply 1_V ⊔ g†. Partial transpose in V
gives the composite X ⊔ V̄ → J → Y ⊔ V̄ obtained by duality
from f and g.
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

def crossed (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod V J) :
    symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y :=
  symmetricLaws.tensorMap (𝟙 V) f ≫ (symmetricLaws.headSwap v v j).inv ≫ symmetricLaws.tensorMap (𝟙 V)
    (imageDagger partitionFunction traceFolds g)

theorem crossed_dagger (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod V J) :
    imageDagger partitionFunction traceFolds (symmetricLaws.crossed v j f g) =
      (symmetricLaws.tensorMap (𝟙 V) g ≫ (symmetricLaws.headSwap v v j).hom) ≫
        symmetricLaws.tensorMap (𝟙 V) (imageDagger partitionFunction traceFolds f) := by
  simp only [crossed, symmetricLaws.headSwap_unitary, imageDagger_comp, tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_invol,
    Category.assoc]

theorem partialTranspose_crossed (hc : symmetricLaws.DualityTensorIdentity v v)
    (f : X ⟶ symmetricLaws.prod V J) (g : Y ⟶ symmetricLaws.prod V J) :
    symmetricLaws.partialTranspose x y v (symmetricLaws.crossed v j f g) =
      symmetricLaws.dualizeFirstOutput j v x f ≫ imageDagger partitionFunction traceFolds
        (symmetricLaws.dualizeFirstOutput j v y g) := by
  rw [partialTranspose, symmetricLaws.crossed_dagger, ← symmetricLaws.dualizeFirstOutput_post
    (symmetricLaws.prodHSProjector v j) x,
    symmetricLaws.dualizeFirstOutput_tensor y j v v hc g, imageDagger_comp, imageDagger_invol,
    imageDagger_comp, ← symmetricLaws.assocIso_unitary, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, symmetricLaws.dualizeFirstOutput_post j (symmetricLaws.prodHSProjector y
      (symmetricLaws.dualHSProjector v))]
  simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

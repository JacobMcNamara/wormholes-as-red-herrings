module

public import Wormholes.CupSwap

/-!
# The conjugate equations for the maps of (8.9)

We prove the adjoints of the two zigzag identities. In the first
calculation, exchanging the two copies of X and applying θ_{X̄}
to the middle factor sends coev_X ⊔ 1_X to 1_X ⊔ ev_X†, up to
associators. Composing with coev_X† ⊔ 1_X gives 1_X.
In the second, the same twist on the X̄ of the pair X ⊔ X̄ gives
(ev_X† ⊔ 1_{X̄}), and composition with 1_{X̄} ⊔ coev_X† gives 1_{X̄}.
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

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)
  (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include h

theorem snake_source :
    (symmetricLaws.unitRIso x unitorLaws).hom ≫
      symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.evAdjoint x twistLaws) ≫
      (symmetricLaws.assocIso x (symmetricLaws.dualHSProjector x) x).inv ≫
      symmetricLaws.tensorMap (imageDagger partitionFunction traceFolds (symmetricLaws.coev x)) (𝟙 X) ≫
      (symmetricLaws.unitLIso x unitorLaws).inv = 𝟙 X := by
  have he := symmetricLaws.left_contraction_on_image x unitorLaws twistLaws
  rw [symmetricLaws.insertCoevLeft_exchangeOuterLeft x unitorLaws twistLaws h, insertCoevLeft,
    imageDagger_comp, ← symmetricLaws.unitLIso_unitary] at he
  simpa only [Category.assoc, tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id] using he

include inv

theorem snake_dual :
    (symmetricLaws.unitLIso (symmetricLaws.dualHSProjector x) unitorLaws).hom ≫
      symmetricLaws.tensorMap (symmetricLaws.evAdjoint x twistLaws) (𝟙 (symmetricLaws.dualObj x)) ≫
      (symmetricLaws.assocIso (symmetricLaws.dualHSProjector x) x (symmetricLaws.dualHSProjector x)).hom ≫
      symmetricLaws.tensorMap (𝟙 (symmetricLaws.dualObj x)) (imageDagger partitionFunction traceFolds
        (symmetricLaws.coev x)) ≫
      (symmetricLaws.unitRIso (symmetricLaws.dualHSProjector x) unitorLaws).inv =
        𝟙 (symmetricLaws.dualObj x) := by
  have he := symmetricLaws.right_contraction_on_image x unitorLaws twistLaws
  rw [symmetricLaws.insertCoevRight_exchangeOuterRight x unitorLaws twistLaws h inv, insertCoevRight,
    imageDagger_comp, ← symmetricLaws.unitRIso_unitary] at he
  simpa only [Category.assoc, tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id] using he

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

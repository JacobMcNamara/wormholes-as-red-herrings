module

public import Wormholes.BUOuterContractions
public import Wormholes.EvaluationAdjoint

/-!
# Exchanging coev_X with the remaining tensor factor

Naturality of the symmetry exchanges coev_X with 1_X or 1_{X̄}.
Together with the twist this expresses the resulting maps using ev_X†.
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

theorem insertCoevLeft_swap :
    symmetricLaws.insertCoevLeft x unitorLaws ≫ (symmetricLaws.swapIso (symmetricLaws.prodHSProjector x
      (symmetricLaws.dualHSProjector x)) x).hom =
      (symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.coev x) := by
  unfold insertCoevLeft tensorMap
  rw [Category.assoc, symmetricLaws.swapIso_natural (emptyRep partitionFunction traceFolds spatial) x _ _
    (symmetricLaws.coev x) (𝟙 X),
    ← Category.assoc, symmetricLaws.unitLIso_swap unitorLaws h x]

theorem insertCoevLeft_exchangeOuterLeft :
    symmetricLaws.insertCoevLeft x unitorLaws ≫ symmetricLaws.exchangeOuterLeft x
      (symmetricLaws.dualHSProjector x) twistLaws =
      ((symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙 X)
        (symmetricLaws.evAdjoint x twistLaws)) ≫
        (symmetricLaws.assocIso x (symmetricLaws.dualHSProjector x) x).inv := by
  rw [exchangeOuterLeft, ← Category.assoc, ← Category.assoc, symmetricLaws.insertCoevLeft_swap x unitorLaws h,
    Category.assoc (symmetricLaws.unitRIso _ _).hom]
  unfold tensorMap evAdjoint
  rw [← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

include inv

theorem unitRIso_swap :
    (symmetricLaws.unitRIso x unitorLaws).hom ≫ (symmetricLaws.swapIso x (emptyRep partitionFunction traceFolds
      spatial)).hom = (symmetricLaws.unitLIso x unitorLaws).hom := by
  rw [← symmetricLaws.unitLIso_swap unitorLaws h x, Category.assoc, symmetricLaws.swapIso_comp inv,
    Category.comp_id]

theorem insertCoevRight_swap :
    symmetricLaws.insertCoevRight x unitorLaws ≫ (symmetricLaws.swapIso (symmetricLaws.dualHSProjector x)
      (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector x))).hom =
      (symmetricLaws.unitLIso (symmetricLaws.dualHSProjector x) unitorLaws).hom ≫ symmetricLaws.tensorMap
        (symmetricLaws.coev x) (𝟙 (symmetricLaws.dualObj x)) := by
  unfold insertCoevRight tensorMap
  rw [Category.assoc, symmetricLaws.swapIso_natural (symmetricLaws.dualHSProjector x)
    (emptyRep partitionFunction traceFolds spatial) _ _ (𝟙 _) (symmetricLaws.coev x),
    ← Category.assoc, symmetricLaws.unitRIso_swap (symmetricLaws.dualHSProjector x) unitorLaws h inv]

theorem insertCoevRight_exchangeOuterRight :
    symmetricLaws.insertCoevRight x unitorLaws ≫ symmetricLaws.exchangeOuterRight x
      (symmetricLaws.dualHSProjector x) twistLaws =
      ((symmetricLaws.unitLIso (symmetricLaws.dualHSProjector x) unitorLaws).hom ≫ symmetricLaws.tensorMap
        (symmetricLaws.evAdjoint x twistLaws) (𝟙 (symmetricLaws.dualObj x))) ≫
        (symmetricLaws.assocIso (symmetricLaws.dualHSProjector x) x (symmetricLaws.dualHSProjector x)).hom := by
  rw [exchangeOuterRight, ← Category.assoc, ← Category.assoc, symmetricLaws.insertCoevRight_swap x unitorLaws
    h inv,
    Category.assoc (symmetricLaws.unitLIso _ _).hom]
  unfold tensorMap evAdjoint
  rw [← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

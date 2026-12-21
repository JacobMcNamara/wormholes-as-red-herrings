module

public import Wormholes.CupNaturality
public import Wormholes.LeftContraction
public import Wormholes.RightContraction

/-!
# Insertion of coev_X on either side of a tensor product

Identify coev_X ⊔ 1_X and 1_{X̄} ⊔ coev_X with their
Hilbert–Schmidt kets for use in the conjugate equations.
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

variable (unitorLaws : boundaryOps.UnitorLaws)

def insertCoevLeft : X ⟶ symmetricLaws.prod (symmetricLaws.prod X (symmetricLaws.dualObj x)) X :=
  (symmetricLaws.unitLIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (symmetricLaws.coev x) (𝟙 X)

def insertCoevRight : symmetricLaws.dualObj x ⟶ symmetricLaws.prod (symmetricLaws.dualObj x)
    (symmetricLaws.prod X (symmetricLaws.dualObj x)) :=
  (symmetricLaws.unitRIso (symmetricLaws.dualHSProjector x) unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙
    (symmetricLaws.dualObj x)) (symmetricLaws.coev x)

theorem insertCoevLeft_ket : x.outKet (symmetricLaws.insertCoevLeft x unitorLaws) =
    symmetricLaws.leftInsertion x := by
  rw [insertCoevLeft, x.outKet_comp cylinders (symmetricLaws.prodHSProjector (emptyRep partitionFunction
    traceFolds spatial) x),
    symmetricLaws.outKet_post x (boundaryOps.unitL X.obj) _ rfl]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, symmetricLaws.coev_ket, x.outKet_id cylinders]
  rfl

theorem insertCoevRight_ket : (symmetricLaws.dualHSProjector x).outKet (symmetricLaws.insertCoevRight x
    unitorLaws) = symmetricLaws.rightInsertion x := by
  rw [insertCoevRight, (symmetricLaws.dualHSProjector x).outKet_comp cylinders (symmetricLaws.prodHSProjector
    (symmetricLaws.dualHSProjector x) (emptyRep partitionFunction traceFolds spatial)),
    symmetricLaws.outKet_post (symmetricLaws.dualHSProjector x) (boundaryOps.unitR _) _ rfl]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, symmetricLaws.coev_ket, (symmetricLaws.dualHSProjector x).outKet_id cylinders]
  rfl

theorem insertCoevLeft_norm :
    symmetricLaws.insertCoevLeft x unitorLaws ≫ imageDagger partitionFunction traceFolds
      (symmetricLaws.insertCoevLeft x unitorLaws) = ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 X := by
  let z := symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector x)) x
  apply x.outKet_injective
  rw [x.outKet_comp cylinders z, x.outKet_dagger cylinders z, symmetricLaws.insertCoevLeft_ket, x.outKet_smul,
    x.outKet_id cylinders]
  exact symmetricLaws.leftInsertion_dagger_compose x unitorLaws

theorem insertCoevRight_norm :
    symmetricLaws.insertCoevRight x unitorLaws ≫ imageDagger partitionFunction traceFolds
      (symmetricLaws.insertCoevRight x unitorLaws) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (symmetricLaws.dualObj x) := by
  let d := symmetricLaws.dualHSProjector x
  let z := symmetricLaws.prodHSProjector d (symmetricLaws.prodHSProjector x d)
  apply d.outKet_injective
  rw [d.outKet_comp cylinders z, d.outKet_dagger cylinders z, symmetricLaws.insertCoevRight_ket, d.outKet_smul,
    d.outKet_id cylinders]
  exact symmetricLaws.rightInsertion_dagger_self unitorLaws x

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

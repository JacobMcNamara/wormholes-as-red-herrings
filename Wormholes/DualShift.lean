module

public import Wormholes.PartialTranspose
public import Wormholes.PartialDualityProduct

/-!
# Applying duality in the presence of a second copy of V̄

Reassociate (V ⊔ X) ⊔ V̄ before using Frobenius reciprocity.
Thus a morphism Y → (V ⊔ X) ⊔ V̄ gives one from Y ⊔ V̄ to X ⊔ V̄.
Applying this to the adjoint of a morphism obtained by duality
computes a partial transpose.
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

def shiftDual (p : Y ⟶ symmetricLaws.prod (symmetricLaws.prod V X) (symmetricLaws.dualObj v)) :
    symmetricLaws.prod Y (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod X (symmetricLaws.dualObj v) :=
  symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) v y
    (p ≫ (symmetricLaws.assocIso v x (symmetricLaws.dualHSProjector v)).hom)

theorem shiftDual_inner (p q : Y ⟶ symmetricLaws.prod (symmetricLaws.prod V X) (symmetricLaws.dualObj v)) :
    inner ℂ ((symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.shiftDual x y v p))
        ((symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)).outKet (symmetricLaws.shiftDual
          x y v q)) =
      inner ℂ (y.outKet p) (y.outKet q) := by
  unfold shiftDual
  rw [symmetricLaws.dualizeFirstOutput_inner, y.outKet_inner_post _ (symmetricLaws.assocIso_unitary v x
    (symmetricLaws.dualHSProjector v))]

theorem shiftDual_dualizeFirstOutput (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.shiftDual x y v
        (imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput y v
          (symmetricLaws.prodHSProjector v x) p)) =
      symmetricLaws.partialTranspose y x v (imageDagger partitionFunction traceFolds p) := by
  rw [partialTranspose, imageDagger_invol]
  rfl

variable {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)

def raiseDual (h : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ O) (f : O ⟶ symmetricLaws.prod X
    (symmetricLaws.dualObj v)) :
    O ⟶ symmetricLaws.prod (symmetricLaws.prod V X) (symmetricLaws.dualObj v) :=
  symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) v o
    (h ≫ f) ≫
    (symmetricLaws.assocIso v x (symmetricLaws.dualHSProjector v)).inv

theorem shiftDual_product (h : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ O)
    (f : O ⟶ symmetricLaws.prod X (symmetricLaws.dualObj v)) (g : O ⟶ Y) :
    symmetricLaws.shiftDual x y v (imageDagger partitionFunction traceFolds g ≫
      symmetricLaws.raiseDual x v o h f) =
      imageDagger partitionFunction traceFolds
        (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          v))) ≫ f := by
  simp only [shiftDual, raiseDual, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact symmetricLaws.dualizeFirstOutput_comp (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
    v)) y v o h f g


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

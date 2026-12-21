module

public import Wormholes.DualizeFirstOutputUnit
public import Wormholes.PartialTraceDual

/-!
# Partial transpose in 𝒞_BU^fd

We use the duality of §8.2 twice to identify

    Hom(V ⊔ X, V ⊔ Y) ≃ Hom(X ⊔ V̄, Y ⊔ V̄).

Apply Frobenius reciprocity to p†, take the adjoint, reassociate,
and apply Frobenius reciprocity again. This preserves the Hilbert
space inner product on morphisms. The order of the factors matters.
In particular, exchanging two copies of an odd V contributes a sign
in the calculation on the identity (`partialTranspose_id`).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

/-- Partial transpose in V, with V̄ on the right in both source and target. -/
def partialTranspose (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj v) :=
  symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)) v x
    (imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x v
      (symmetricLaws.prodHSProjector v y) (imageDagger partitionFunction traceFolds p)) ≫
      (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector v)).hom)

/-- Inverse partial transpose, using the inverse associator. -/
def undoPartialTranspose (p : symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y
    (symmetricLaws.dualObj v)) :
    symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y :=
  imageDagger partitionFunction traceFolds (symmetricLaws.undoDualizeFirstOutput x v
    (symmetricLaws.prodHSProjector v y)
    (imageDagger partitionFunction traceFolds (symmetricLaws.undoDualizeFirstOutput
      (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)) v x p ≫
      (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector v)).inv)))

theorem undoPartialTranspose_partialTranspose (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.undoPartialTranspose x y v (symmetricLaws.partialTranspose x y v p) = p := by
  simp only [undoPartialTranspose, partialTranspose, symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput,
    Category.assoc, Iso.hom_inv_id,
    Category.comp_id, imageDagger_invol]

theorem partialTranspose_undoPartialTranspose (p : symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶
    symmetricLaws.prod Y (symmetricLaws.dualObj v)) :
    symmetricLaws.partialTranspose x y v (symmetricLaws.undoPartialTranspose x y v p) = p := by
  simp only [partialTranspose, undoPartialTranspose, imageDagger_invol,
    symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem partialTranspose_surjective : Function.Surjective (symmetricLaws.partialTranspose x y v) :=
  fun p => ⟨symmetricLaws.undoPartialTranspose x y v p, symmetricLaws.partialTranspose_undoPartialTranspose
    x y v p⟩

theorem partialTranspose_injective : Function.Injective (symmetricLaws.partialTranspose x y v) :=
  Function.LeftInverse.injective (symmetricLaws.undoPartialTranspose_partialTranspose x y v)

theorem partialTranspose_inner (p q : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    inner ℂ ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.partialTranspose x y v p))
        ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
          (symmetricLaws.partialTranspose x y v q)) =
      inner ℂ ((symmetricLaws.prodHSProjector v x).outKet p) ((symmetricLaws.prodHSProjector v x).outKet q) := by
  unfold partialTranspose
  rw [symmetricLaws.dualizeFirstOutput_inner, x.outKet_inner_post _ (symmetricLaws.assocIso_unitary v y
    (symmetricLaws.dualHSProjector v)),
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector v y)
      (symmetricLaws.dualHSProjector v)).outKet_dagger cylinders x,
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector v y)
      (symmetricLaws.dualHSProjector v)).outKet_dagger cylinders x,
    bordisms.dagger_inner, symmetricLaws.dualizeFirstOutput_inner,
    (symmetricLaws.prodHSProjector v x).outKet_dagger cylinders (symmetricLaws.prodHSProjector v y),
    (symmetricLaws.prodHSProjector v x).outKet_dagger cylinders (symmetricLaws.prodHSProjector v y),
      bordisms.dagger_inner, star_star]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

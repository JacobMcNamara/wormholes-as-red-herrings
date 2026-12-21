module

public import Wormholes.PartialTransposeLinear
public import Wormholes.DualizeFirstOutputTensor

/-!
# Partial transpose with different input and output factors

The same argument by duality gives the identification

    Hom(W ⊔ X, V ⊔ Y) ≃ Hom(X ⊔ V̄, Y ⊔ W̄).

Here V and W need not be equal. We recover `partialTranspose`
when they coincide.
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

def partialTransposeBetween (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj w) :=
  symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w)) v x
    (imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x w
      (symmetricLaws.prodHSProjector v y) (imageDagger partitionFunction traceFolds p)) ≫
      (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector w)).hom)

def undoPartialTransposeBetween (p : symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y
    (symmetricLaws.dualObj w)) :
    symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y :=
  imageDagger partitionFunction traceFolds (symmetricLaws.undoDualizeFirstOutput x w
    (symmetricLaws.prodHSProjector v y)
    (imageDagger partitionFunction traceFolds (symmetricLaws.undoDualizeFirstOutput
      (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w)) v x p ≫
      (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector w)).inv)))


theorem undoPartialTransposeBetween_partialTransposeBetween (p : symmetricLaws.prod W X ⟶
    symmetricLaws.prod V Y) :
    symmetricLaws.undoPartialTransposeBetween x y v w (symmetricLaws.partialTransposeBetween x y v w p) = p := by
  simp only [undoPartialTransposeBetween, partialTransposeBetween,
    symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, imageDagger_invol]

theorem partialTransposeBetween_undoPartialTransposeBetween (p : symmetricLaws.prod X (symmetricLaws.dualObj
    v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj w)) :
    symmetricLaws.partialTransposeBetween x y v w (symmetricLaws.undoPartialTransposeBetween x y v w p) = p := by
  simp only [partialTransposeBetween, undoPartialTransposeBetween, imageDagger_invol,
    symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem partialTransposeBetween_inner (p q : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    inner ℂ ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.partialTransposeBetween x y v w p))
        ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
          (symmetricLaws.partialTransposeBetween x y v w q)) =
      inner ℂ ((symmetricLaws.prodHSProjector w x).outKet p) ((symmetricLaws.prodHSProjector w x).outKet q) := by
  unfold partialTransposeBetween
  rw [symmetricLaws.dualizeFirstOutput_inner, x.outKet_inner_post _ (symmetricLaws.assocIso_unitary v y
    (symmetricLaws.dualHSProjector w)),
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector v y)
      (symmetricLaws.dualHSProjector w)).outKet_dagger cylinders x,
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector v y)
      (symmetricLaws.dualHSProjector w)).outKet_dagger cylinders x,
    bordisms.dagger_inner, symmetricLaws.dualizeFirstOutput_inner,
    (symmetricLaws.prodHSProjector w x).outKet_dagger cylinders (symmetricLaws.prodHSProjector v y),
    (symmetricLaws.prodHSProjector w x).outKet_dagger cylinders (symmetricLaws.prodHSProjector v y),
      bordisms.dagger_inner, star_star]

theorem partialTransposeBetween_add (p q : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween x y v w (p + q) = symmetricLaws.partialTransposeBetween x y v w p +
      symmetricLaws.partialTransposeBetween x y v w q := by
  simp only [partialTransposeBetween, dualizeFirstOutput, imageDagger_add, Preadditive.add_comp, map_add]

theorem partialTransposeBetween_smul (c : ℂ) (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween x y v w (c • p) = c • symmetricLaws.partialTransposeBetween x y v
      w p := by
  simp only [partialTransposeBetween, dualizeFirstOutput, imageDagger_smul, Linear.smul_comp, map_smul,
    star_star]

def partialTransposeBetweenLinear : (symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) ≃ₗ[ℂ]
    (symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj w)) where
  toFun := symmetricLaws.partialTransposeBetween x y v w
  invFun := symmetricLaws.undoPartialTransposeBetween x y v w
  left_inv := symmetricLaws.undoPartialTransposeBetween_partialTransposeBetween x y v w
  right_inv := symmetricLaws.partialTransposeBetween_undoPartialTransposeBetween x y v w
  map_add' := symmetricLaws.partialTransposeBetween_add x y v w
  map_smul' := symmetricLaws.partialTransposeBetween_smul x y v w

theorem partialTransposeBetween_surjective : Function.Surjective (symmetricLaws.partialTransposeBetween x y
    v w) :=
  (symmetricLaws.partialTransposeBetweenLinear x y v w).surjective

theorem partialTransposeBetween_same (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween x y v v p = symmetricLaws.partialTranspose x y v p := rfl

theorem partialTransposeBetween_pre (f : J ⟶ X) (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween j y v w (symmetricLaws.tensorMap (𝟙 W) f ≫ p) =
      symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.partialTransposeBetween x y v
        w p := by
  have hf : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 W) f) =
      symmetricLaws.tensorMap (𝟙 W) (imageDagger partitionFunction traceFolds f) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id]
  unfold partialTransposeBetween
  rw [imageDagger_comp, hf, ← symmetricLaws.dualizeFirstOutput_post x j w (symmetricLaws.prodHSProjector v y),
    imageDagger_comp, imageDagger_invol, Category.assoc,
    symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w))
      v x j]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

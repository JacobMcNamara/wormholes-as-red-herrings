module

public import Wormholes.PartialTranspose

/-!
# Linearity and naturality of the partial transpose

Each of the two adjoints conjugates scalars, so the composite
is complex linear. Precomposition by 1_V ⊔ f becomes
precomposition by f ⊔ 1_{V̄}.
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
  {X Y V D' : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem partialTranspose_add (p q : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose x y v (p + q) = symmetricLaws.partialTranspose x y v p +
      symmetricLaws.partialTranspose x y v q := by
  simp only [partialTranspose, dualizeFirstOutput, imageDagger_add, Preadditive.add_comp, map_add]

theorem partialTranspose_smul (c : ℂ) (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose x y v (c • p) = c • symmetricLaws.partialTranspose x y v p := by
  simp only [partialTranspose, dualizeFirstOutput, imageDagger_smul, Linear.smul_comp, map_smul, star_star]

/-- Partial transpose as a complex linear equivalence. -/
def partialTransposeLinear : (symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) ≃ₗ[ℂ]
    (symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj v)) where
  toFun := symmetricLaws.partialTranspose x y v
  invFun := symmetricLaws.undoPartialTranspose x y v
  left_inv := symmetricLaws.undoPartialTranspose_partialTranspose x y v
  right_inv := symmetricLaws.partialTranspose_undoPartialTranspose x y v
  map_add' := symmetricLaws.partialTranspose_add x y v
  map_smul' := symmetricLaws.partialTranspose_smul x y v

@[simp] theorem partialTransposeLinear_apply (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeLinear x y v p = symmetricLaws.partialTranspose x y v p := rfl

theorem partialTranspose_pre (d : D'.HSProjector) (f : D' ⟶ X) (p : symmetricLaws.prod V X ⟶
    symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose d y v (symmetricLaws.tensorMap (𝟙 V) f ≫ p) =
      symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.partialTranspose x y v p := by
  have hf : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 V) f) =
      symmetricLaws.tensorMap (𝟙 V) (imageDagger partitionFunction traceFolds f) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id]
  unfold partialTranspose
  rw [imageDagger_comp, hf, ← symmetricLaws.dualizeFirstOutput_post x d v (symmetricLaws.prodHSProjector v y),
    imageDagger_comp, imageDagger_invol, Category.assoc,
    symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v))
      v x d]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

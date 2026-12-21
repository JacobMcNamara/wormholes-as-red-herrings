module

public import Wormholes.DualizeFirstOutput

/-!
# Partial trace against a morphism u ∶ V → W

For f ∶ V ⊔ X → W ⊔ Y take the partial trace of
(u† ⊔ 1_Y) ∘ f over V. The resulting morphism X → Y is
characterized by its inner products with g ∶ X → Y, computed
by pairing f with u ⊔ g.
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
  {X Y V W O : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector)

/-- Slice the first tensor factor against `u`, using its adjoint and the
partial trace over the represented domain of `u`. -/
def partialTraceAgainst (u : V ⟶ W) (f : symmetricLaws.prod V X ⟶ symmetricLaws.prod W Y) : X ⟶ Y :=
  symmetricLaws.leftTrace x y v (f ≫ symmetricLaws.tensorMap (imageDagger partitionFunction traceFolds u) (𝟙 Y))

/-- The slice is adjoint to tensoring a test arrow with `u`. -/
theorem partialTraceAgainst_pairing (_w : W.HSProjector) (u : V ⟶ W) (g : X ⟶ Y)
    (f : symmetricLaws.prod V X ⟶ symmetricLaws.prod W Y) :
    inner ℂ ((symmetricLaws.prodHSProjector v x).outKet (symmetricLaws.tensorMap u g))
      ((symmetricLaws.prodHSProjector v x).outKet f) =
      inner ℂ (x.outKet g) (x.outKet (symmetricLaws.partialTraceAgainst x y v u f)) := by
  have ht : symmetricLaws.tensorMap (𝟙 V) g ≫ symmetricLaws.tensorMap u (𝟙 Y) = symmetricLaws.tensorMap u g := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp,
      Category.id_comp, Category.comp_id]
  have hd : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap u (𝟙 Y)) =
      symmetricLaws.tensorMap (imageDagger partitionFunction traceFolds u) (𝟙 Y) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id]
  rw [← ht, (symmetricLaws.prodHSProjector v x).outKet_inner_postcomp, hd]
  exact (symmetricLaws.leftTrace_pairing x y v g _).symm

/-- For a product f ∘ g†, apply Frobenius reciprocity to g and to (u† ⊔ 1_Y) ∘ f before composing. -/
theorem partialTraceAgainst_product (o : O.HSProjector) (u : V ⟶ W)
    (g : O ⟶ symmetricLaws.prod V X) (f : O ⟶ symmetricLaws.prod W Y) :
    symmetricLaws.partialTraceAgainst x y v u (imageDagger partitionFunction traceFolds g ≫ f) =
      imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput x v o g) ≫
        symmetricLaws.dualizeFirstOutput y v o (f ≫ symmetricLaws.tensorMap (imageDagger partitionFunction
          traceFolds u) (𝟙 Y)) := by
  unfold partialTraceAgainst
  rw [Category.assoc]
  exact (symmetricLaws.dualizeFirstOutput_partial x y v o g _).symm

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

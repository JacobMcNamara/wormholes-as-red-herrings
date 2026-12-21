module

public import Wormholes.DualizeFirstOutputFixedDomain

/-!
# A composition identity for Frobenius reciprocity

Let h ∶ O ⊔ V̄ → O, f ∶ O → X and g ∶ O → Y. Take the morphism
O → V ⊔ X corresponding to f ∘ h by duality and precompose by g†.
The result corresponds to f ∘ h ∘ (g† ⊔ 1_{V̄}).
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
  {X Y V O : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) (o : O.HSProjector)

/-- Naturality with respect to g†, with the last two factors written as an adjoint. -/
theorem dualizeFirstOutput_comp (h : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ O)
    (f : O ⟶ X) (g : O ⟶ Y) :
    symmetricLaws.dualizeFirstOutput x v y (imageDagger partitionFunction traceFolds g ≫
      symmetricLaws.undoDualizeFirstOutput x v o (h ≫ f)) =
      imageDagger partitionFunction traceFolds
        (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          v))) ≫ f := by
  rw [← symmetricLaws.dualizeFirstOutput_pre x v o y (imageDagger partitionFunction traceFolds g),
    symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput]
  simp only [imageDagger_comp, imageDagger_invol, tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

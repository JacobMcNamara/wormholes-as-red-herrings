module

public import Wormholes.DualizeFirstOutputFixedDomain

/-!
# The unit of the adjunction (− ⊔ V̄) ⊣ (V ⊔ −)

The identity of X ⊔ V̄ corresponds by duality to
η_X ∶ X → V ⊔ (X ⊔ V̄). We prove naturality in X, express the
inverse identification of morphisms using η_X, and show that the
partial trace of η_X η_X† over V is the identity of X ⊔ V̄.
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
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds}

/-- The morphism corresponding to the identity of X ⊔ V̄ by Frobenius reciprocity. -/
def dualityUnit (x : X.HSProjector) (v : V.HSProjector) : X ⟶ symmetricLaws.prod V (symmetricLaws.prod X
    (symmetricLaws.dualObj v)) :=
  symmetricLaws.undoDualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) v x
    (𝟙 _)

theorem dualizeFirstOutput_dualityUnit (x : X.HSProjector) (v : V.HSProjector) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) v x
      (symmetricLaws.dualityUnit x v) = 𝟙 _ :=
  symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput _ _ _ _

theorem dualityUnit_comp (x : X.HSProjector) (v : V.HSProjector) (y : Y.HSProjector)
    (g : symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ Y) :
    symmetricLaws.dualityUnit x v ≫ symmetricLaws.tensorMap (𝟙 V) g = symmetricLaws.undoDualizeFirstOutput
      y v x g := by
  rw [← symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput y v x (symmetricLaws.dualityUnit x v ≫
    symmetricLaws.tensorMap (𝟙 V) g),
    ← symmetricLaws.dualizeFirstOutput_post (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
      v)) y v x,
    symmetricLaws.dualizeFirstOutput_dualityUnit, Category.id_comp]

theorem dualityUnit_natural (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) (f : X ⟶ Y) :
    f ≫ symmetricLaws.dualityUnit y v =
      symmetricLaws.dualityUnit x v ≫ symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap f (𝟙
        (symmetricLaws.dualObj v))) := by
  rw [symmetricLaws.dualityUnit_comp x v (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)),
    ← symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput (symmetricLaws.prodHSProjector y
      (symmetricLaws.dualHSProjector v)) v x (f ≫ symmetricLaws.dualityUnit y v),
    ← symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector
      v)) v y x,
    symmetricLaws.dualizeFirstOutput_dualityUnit, Category.comp_id]

theorem dualityUnit_trace (x : X.HSProjector) (v : V.HSProjector) :
    symmetricLaws.leftTrace (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) v
      (imageDagger partitionFunction traceFolds (symmetricLaws.dualityUnit x v) ≫
        symmetricLaws.dualityUnit x v) = 𝟙 _ := by
  rw [← symmetricLaws.dualizeFirstOutput_partial _ _ v x, symmetricLaws.dualizeFirstOutput_dualityUnit,
    imageDagger_id, Category.id_comp]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

module

public import Wormholes.HeadSwap
public import Wormholes.DualizeFirstOutputUnit

/-!
# Frobenius reciprocity after tensoring with an identity

For f ∶ X → V ⊔ Y, the corresponding formula for 1_W ⊔ f
exchanges W with V and reassociates with V̄. Naturality reduces
the calculation to the case where f is the identity.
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
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)

def DualityTensorIdentity : Prop :=
  ∀ {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector w y) v (symmetricLaws.prodHSProjector w
      (symmetricLaws.prodHSProjector v y))
      (symmetricLaws.headSwap w v y).hom =
    (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector v)).hom ≫
      symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.dualizeFirstOutput y v (symmetricLaws.prodHSProjector v y)
        (𝟙 _))

theorem dualizeFirstOutput_tensor (hc : symmetricLaws.DualityTensorIdentity v w) (f : X ⟶
    symmetricLaws.prod V Y) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector w y) v (symmetricLaws.prodHSProjector w x)
      (symmetricLaws.tensorMap (𝟙 W) f ≫ (symmetricLaws.headSwap w v y).hom) =
      (symmetricLaws.assocIso w x (symmetricLaws.dualHSProjector v)).hom ≫ symmetricLaws.tensorMap (𝟙 W)
        (symmetricLaws.dualizeFirstOutput y v x f) := by
  have he : symmetricLaws.dualizeFirstOutput y v x f =
      symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.dualizeFirstOutput y v
        (symmetricLaws.prodHSProjector v y) (𝟙 _) := by
    rw [symmetricLaws.dualizeFirstOutput_pre, Category.comp_id]
  rw [← symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.prodHSProjector w y) v
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector v y)),
    hc y, he]
  unfold tensorMap
  rw [← Category.assoc, symmetricLaws.assocIso_natural w x (symmetricLaws.dualHSProjector v)
    w (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector v), Category.assoc,
    ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

/-- The order of exchanging the two leading factors and rebracketing
the trailing dual does not affect the resulting arrow. -/
def SwapSquare : Prop :=
  ∀ {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector v)).inv ≫
      symmetricLaws.tensorMap (symmetricLaws.headSwap w v y).hom (𝟙 (symmetricLaws.dualObj v)) ≫
        (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector w y) (symmetricLaws.dualHSProjector v)).hom =
    symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.assocIso v y (symmetricLaws.dualHSProjector v)).hom ≫
      (symmetricLaws.headSwap w v (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v))).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso w y (symmetricLaws.dualHSProjector v)).inv


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

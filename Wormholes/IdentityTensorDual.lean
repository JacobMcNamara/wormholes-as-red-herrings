module

public import Wormholes.SlideExchange

/-!
# Dual morphisms tensored with the identity of O

For u ∶ V → W, the morphism O ⊔ W̄ → O ⊔ V̄ is defined using
the unit of the adjunction. It is natural in O and compatible
with tensoring on the left by an identity.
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
  {X V W O O' K : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (v : V.HSProjector) (w : W.HSProjector)
  (o : O.HSProjector) (o' : O'.HSProjector) (k : K.HSProjector)

/-- Apply u on the V factor of the unit and then use duality for W. -/
def idTensorDual (u : V ⟶ W) : symmetricLaws.prod O (symmetricLaws.dualObj w) ⟶ symmetricLaws.prod O
    (symmetricLaws.dualObj v) :=
  symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v)) w o
    (symmetricLaws.dualityUnit o v ≫ symmetricLaws.tensorMap u (𝟙 (symmetricLaws.prod O (symmetricLaws.dualObj
      v))))

/-- Postcomposition by u ⊔ 1_X corresponds to precomposition by the dual of u tensored on the left by 1_O. -/
theorem dualizeFirstOutput_idTensorDual (u : V ⟶ W) (f : O ⟶ symmetricLaws.prod V X) :
    symmetricLaws.dualizeFirstOutput x w o (f ≫ symmetricLaws.tensorMap u (𝟙 X)) =
      symmetricLaws.idTensorDual v w o u ≫ symmetricLaws.dualizeFirstOutput x v o f := by
  have he : symmetricLaws.tensorMap u (𝟙 (symmetricLaws.prod O (symmetricLaws.dualObj v))) ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.dualizeFirstOutput x v o f) =
      symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.dualizeFirstOutput x v o f) ≫ symmetricLaws.tensorMap u
        (𝟙 X) := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.comp_id, Category.id_comp]
  rw [idTensorDual, symmetricLaws.dualizeFirstOutput_post (symmetricLaws.prodHSProjector o
    (symmetricLaws.dualHSProjector v)) x w o,
    Category.assoc, he, ← Category.assoc (symmetricLaws.dualityUnit o v), symmetricLaws.dualityUnit_comp o v x,
    symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput]

@[reassoc]
theorem idTensorDual_natural (u : V ⟶ W) (a : O ⟶ O') :
    symmetricLaws.tensorMap a (𝟙 (symmetricLaws.dualObj w)) ≫ symmetricLaws.idTensorDual v w o' u =
      symmetricLaws.idTensorDual v w o u ≫ symmetricLaws.tensorMap a (𝟙 (symmetricLaws.dualObj v)) := by
  have he := symmetricLaws.dualizeFirstOutput_idTensorDual (symmetricLaws.prodHSProjector o'
    (symmetricLaws.dualHSProjector v)) v w o u
    (a ≫ symmetricLaws.dualityUnit o' v)
  rw [Category.assoc, ← symmetricLaws.dualizeFirstOutput_pre _ w o' o, ← symmetricLaws.dualizeFirstOutput_pre
    _ v o' o,
    symmetricLaws.dualizeFirstOutput_dualityUnit, Category.comp_id] at he
  exact he

/-- Compatibility with tensoring on the left by an identity. -/
@[reassoc]
theorem idTensorDual_tensor (hv : symmetricLaws.DualityTensorIdentity v k)
    (hw : symmetricLaws.DualityTensorIdentity w k)
    (u : V ⟶ W) :
    symmetricLaws.idTensorDual v w (symmetricLaws.prodHSProjector k o) u ≫ (symmetricLaws.assocIso k o
      (symmetricLaws.dualHSProjector v)).hom =
      (symmetricLaws.assocIso k o (symmetricLaws.dualHSProjector w)).hom ≫ symmetricLaws.tensorMap (𝟙 K)
        (symmetricLaws.idTensorDual v w o u) := by
  let d := symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v)
  have he := symmetricLaws.dualizeFirstOutput_idTensorDual (symmetricLaws.prodHSProjector k d) v w
    (symmetricLaws.prodHSProjector k o) u
    (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.dualityUnit o v) ≫ (symmetricLaws.headSwap k v d).hom)
  rw [Category.assoc, ← symmetricLaws.headSwap_second d k v w, ← Category.assoc,
    ← symmetricLaws.leftTensor_comp, symmetricLaws.dualizeFirstOutput_tensor o d w k hw,
      symmetricLaws.dualizeFirstOutput_tensor o d v k hv,
    symmetricLaws.dualizeFirstOutput_dualityUnit] at he
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.comp_id] at he
  exact he.symm

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

module

public import Wormholes.IdentityTensorDual

/-!
# Changing the reference for a spectator dual

The adjoint dual action passes through an arbitrary map from a product
of two spectators to a new reference object.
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
  {V W J O K : ProjectorImage bordisms partitionFunction traceFolds}

/-- Apply the reference map to the two spectators, retaining the dual leg. -/
def spectatorRef (j : J.HSProjector) (k : K.HSProjector) (v : V.HSProjector) (r : symmetricLaws.prod K J ⟶ O) :
    symmetricLaws.prod K (symmetricLaws.prod J (symmetricLaws.dualObj v)) ⟶ symmetricLaws.prod O
      (symmetricLaws.dualObj v) :=
  (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector v)).inv ≫ symmetricLaws.tensorMap r (𝟙
    (symmetricLaws.dualObj v))

@[reassoc]
theorem spectatorRef_natural (v : V.HSProjector) (w : W.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector) (k : K.HSProjector) (hv : symmetricLaws.DualityTensorIdentity v k)
      (hw : symmetricLaws.DualityTensorIdentity w k)
    (u : V ⟶ W) (r : symmetricLaws.prod K J ⟶ O) :
    symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds (symmetricLaws.idTensorDual v w
      j u)) ≫
        symmetricLaws.spectatorRef j k w r =
      symmetricLaws.spectatorRef j k v r ≫ imageDagger partitionFunction traceFolds (symmetricLaws.idTensorDual
        v w o u) := by
  have hn := symmetricLaws.idTensorDual_natural_assoc v w o (symmetricLaws.prodHSProjector k j) u
    (imageDagger partitionFunction traceFolds r) (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector
      v)).hom
  rw [symmetricLaws.idTensorDual_tensor v w j k hv hw u] at hn
  have he := congrArg (imageDagger partitionFunction traceFolds) hn
  simpa only [spectatorRef, imageDagger_comp, tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id, imageDagger_invol, symmetricLaws.assocIso_unitary, Category.assoc] using he

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

module

public import Wormholes.BUImageTensor
public import Wormholes.DualParity
public import Wormholes.RealizesPost

/-!
# The twist on disjoint unions of represented projections

Restriction of the geometric twist commutes with tensoring. The singleton
comparison transports this equality to the embedded projection objects.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) (b : B.HSProjector)

namespace BoundaryOps.SymmetricLaws

theorem twistIso_prod :
    (symmetricLaws.twistIso (symmetricLaws.prodHSProjector a b) twistLaws).hom =
      symmetricLaws.tensorMap (symmetricLaws.twistIso a twistLaws).hom (symmetricLaws.twistIso b
        twistLaws).hom := by
  have h := symmetricLaws.realizesPost_tensor a b (boundaryOps.twist A.obj) (boundaryOps.twist B.obj)
    (symmetricLaws.twistIso a twistLaws).hom (symmetricLaws.twistIso b twistLaws).hom rfl rfl
  rw [← twistLaws.pair A.obj B.obj] at h
  unfold RealizesPost at h
  exact Subtype.ext h.symm

end BoundaryOps.SymmetricLaws

namespace CBU

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem imageTwist_tensor :
    (imageMap.{w} (symmetricLaws.twistIso a twistLaws).hom ⊠ₘ imageMap (symmetricLaws.twistIso b
      twistLaws).hom) ≫
        (imageTensor symmetricLaws A B).hom =
      (imageTensor symmetricLaws A B).hom ≫ imageMap (symmetricLaws.twistIso (symmetricLaws.prodHSProjector
        a b) twistLaws).hom := by
  rw [imageTensor_natural, symmetricLaws.twistIso_prod twistLaws a b]

end CBU
end Wormholes.TracePairingData

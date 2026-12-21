module

public import Wormholes.BUImageTranspose
public import Wormholes.BUImageBalance

/-!
# Transpose identities for coev_X and ev_X† on a projector image

The twist and the symmetry are natural, so the transpose identity
for coev_X gives the one for ev_X†. The unitary isomorphisms for
the empty manifold and disjoint union preserve both identities.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A B : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) (b : B.HSProjector)
    (f : A ⟶ B)

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem evAdjoint_transpose :
    symmetricLaws.evAdjoint a twistLaws ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.dualObj a)) f =
      symmetricLaws.evAdjoint b twistLaws ≫ symmetricLaws.tensorMap (imageTranspose symmetricLaws unitorLaws
        a b f) (𝟙 B) := by
  unfold BoundaryOps.SymmetricLaws.evAdjoint
  rw [Category.assoc, Category.assoc,
    ← symmetricLaws.twistedSwap_natural twistLaws a (symmetricLaws.dualHSProjector a) b
      (symmetricLaws.dualHSProjector a),
    ← symmetricLaws.twistedSwap_natural twistLaws b (symmetricLaws.dualHSProjector b) b
      (symmetricLaws.dualHSProjector a),
    ← Category.assoc, coev_transpose symmetricLaws unitorLaws a b f, Category.assoc]

theorem projectedCoev_slide :
    projectedCoev.{w} symmetricLaws a ≫ (imageMap f ⊠ₘ 𝟙 (ofProjector (symmetricLaws.dualObj a))) =
      projectedCoev symmetricLaws b ≫ (𝟙 (ofProjector B) ⊠ₘ imageMap (imageTranspose symmetricLaws unitorLaws
        a b f)) := by
  have h := congrArg (projectedState.{w} symmetricLaws (X := B) (Y := symmetricLaws.dualObj a))
    (coev_transpose symmetricLaws unitorLaws a b f)
  rw [projectedState_tensorMap, projectedState_tensorMap, imageMap_id, imageMap_id] at h
  exact h

theorem projectedEvAdjoint_slide :
    projectedEvAdjoint.{w} symmetricLaws twistLaws a ≫ (𝟙 (ofProjector (symmetricLaws.dualObj a)) ⊠ₘ imageMap
      f) =
      projectedEvAdjoint symmetricLaws twistLaws b ≫
        (imageMap (imageTranspose symmetricLaws unitorLaws a b f) ⊠ₘ 𝟙 (ofProjector B)) := by
  have h := congrArg (projectedState.{w} symmetricLaws (X := symmetricLaws.dualObj a) (Y := B))
    (evAdjoint_transpose symmetricLaws unitorLaws twistLaws a b f)
  rw [projectedState_tensorMap, projectedState_tensorMap, imageMap_id, imageMap_id] at h
  exact h

end Wormholes.TracePairingData.CBU

module

public import Wormholes.BUBarTensorOrder
public import Wormholes.BUBarSector
public import Wormholes.RealizesPost

/-!
# Restriction of the order-reversing conjugation comparison

Apply the geometric tensor comparison to the two support multipliers.
Conjugation identifies each of them with its transpose and identifies
their product with the transpose of the product projection. Thus the
boundary unitary restricts to a unitary on the represented images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

set_option maxHeartbeats 49000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))
  {A B : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) (b : B.HSProjector)

include boundaryGeometry hν in
theorem dualProd_intertwines (V : Obj) (v : bordisms.HSHom partitionFunction V (disjointUnion.obj
    (kets.bar B.obj) (kets.bar A.obj))) :
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (ν A.obj B.obj) V
        ((symmetricLaws.prod (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)).projector V v) =
      (symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b)).projector V
        (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (ν A.obj B.obj) V v) := by
  have h := CBU.barVnFunctor_of_reversed symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds
    boundaryGeometry ν hν
    (CBU.baseMap (𝟙 A)) (CBU.baseMap (𝟙 B))
  have hp : (CBU.barVnFunctor symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds).map
      (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (CBU.baseMap (𝟙 A)) (CBU.baseMap (𝟙 B))) =
      CBU.baseMap (𝟙 (symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b))) :=
    CBU.barVnFunctor_projector symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector a b)
  rw [CBU.barVnFunctor_projector symmetricLaws boundaryGeometry.unitorLaws b,
    CBU.barVnFunctor_projector symmetricLaws boundaryGeometry.unitorLaws a, hp] at h
  exact congrArg (fun f : CBU.baseObject (symmetricLaws.prod (symmetricLaws.dualObj b)
    (symmetricLaws.dualObj a)) ⟶
    CBU.baseObject (symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b)) => f.val V v) h

/-- The reversed comparison restricted to the two represented supports. -/
def dualProdIso : symmetricLaws.prod (symmetricLaws.dualObj b)
    (symmetricLaws.dualObj a) ≅ symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b) :=
  symmetricLaws.ketBoundaryIsos.restrictPostIso partitionFunction symmetricLaws.glue traceFolds
    (symmetricLaws.prod (symmetricLaws.dualObj b) (symmetricLaws.dualObj a))
    (symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b)) (ν A.obj B.obj)
      (symmetricLaws.dualProd_intertwines boundaryGeometry ν hν a b)

theorem realizesPost_dualProdIso :
    symmetricLaws.RealizesPost (ν A.obj B.obj) (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom := rfl

theorem dualProdIso_unitary :
    (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom := rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

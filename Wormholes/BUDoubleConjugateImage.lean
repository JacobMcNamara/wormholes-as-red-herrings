module

public import Wormholes.BUBarDoubleSquare
public import Wormholes.BUBarSector
public import Wormholes.RealizesPost

/-!
# Restricting the geometric double identification

Conjugation carries a represented projection to its transpose. Applying
this twice in the naturality square for the geometric double identification
shows that the boundary unitary restricts to the double transpose image.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {A : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector)

include unitorLaws in
theorem doubleProjection_intertwines (V : Obj) (v : bordisms.HSHom partitionFunction V A.obj) :
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.double A.obj) V (A.projector V v) =
      (symmetricLaws.dualObj (symmetricLaws.dualHSProjector a)).projector V
        (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.double A.obj) V v) := by
  have h := CBU.barCBUvNIso_natural symmetricLaws unitorLaws partitionFunction traceFolds (CBU.baseMap (𝟙 A))
  erw [CBU.barVnFunctor_projector symmetricLaws unitorLaws a,
    CBU.barVnFunctor_projector symmetricLaws unitorLaws (symmetricLaws.dualHSProjector a)] at h
  exact congrArg (fun f : CBU.baseObject A ⟶ CBU.baseObject (symmetricLaws.dualObj
    (symmetricLaws.dualHSProjector a)) =>
    f.val V v) h

/-- The double identification on the underlying boundary restricted to the given support. -/
def doubleProjectionIso : A ≅ symmetricLaws.dualObj (symmetricLaws.dualHSProjector a) :=
  symmetricLaws.ketBoundaryIsos.restrictPostIso partitionFunction symmetricLaws.glue traceFolds A
    (symmetricLaws.dualObj (symmetricLaws.dualHSProjector a)) (boundaryOps.double A.obj)
    (symmetricLaws.doubleProjection_intertwines unitorLaws a)

theorem realizesPost_doubleProjectionIso :
    symmetricLaws.RealizesPost (boundaryOps.double A.obj) (symmetricLaws.doubleProjectionIso unitorLaws
      a).hom := rfl

theorem doubleProjectionIso_unitary :
    (symmetricLaws.doubleProjectionIso unitorLaws a).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.doubleProjectionIso unitorLaws a).hom := rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

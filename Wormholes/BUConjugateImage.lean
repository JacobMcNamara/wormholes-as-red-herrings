module

public import Wormholes.BUSectorDaggerConjugate
public import Wormholes.DualInvolution

/-!
# The projection underlying the conjugate sector

A self-adjoint projection represented by a vector has the same image
under conjugation and under the contravariant transpose. Thus the label
in the two-sided decomposition represents the conjugate projector itself.
The involution on labels is coarser than a double-conjugation law for
vectors.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index)
    {X : ProjectorImage bordisms partitionFunction traceFolds}

theorem conjugate_projector_ket (x : X.HSProjector) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X.obj X.obj x.ket =
      (symmetricLaws.dualHSProjector x).ket := by
  rw [hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_end,
    symmetricLaws.dual_self, symmetricLaws.dualHSProjector_ket]

theorem conjugate_projector (x : X.HSProjector) :
    regularL partitionFunction traceFolds (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds
      X.obj X.obj x.ket) =
      (symmetricLaws.dualObj x).projector := by
  rw [conjugate_projector_ket]
  exact (symmetricLaws.dualHSProjector x).eq

/-- Conjugation intertwines the actual action on every conjugated
auxiliary boundary. -/
theorem conjugate_projector_action (x : X.HSProjector) {B : Obj} (b : bordisms.HSHom partitionFunction B X.obj) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds B X.obj (X.projector B b) =
      (symmetricLaws.dualObj x).projector (kets.bar B) (hsConjugation symmetricLaws unitorLaws
        partitionFunction traceFolds B X.obj b) := by
  rw [← x.eq, ← conjugate_projector symmetricLaws unitorLaws x]
  exact hsConjugation_comp symmetricLaws unitorLaws partitionFunction traceFolds x.ket b

/-- The chosen representative of the conjugate sector is unitarily
isomorphic to the image of the conjugated regular projection. -/
def conjugateSectorIso :
    sector.{w} sectors (symmetricLaws.dualSectorIndex sectors i) ≅ ofProjector.{w} (symmetricLaws.dualObj
      (repHSProjector cylinders sectors i)) :=
  imageEmbedding.{w}.mapIso (symmetricLaws.dualSectorIso sectors i)

theorem conjugateSectorIso_unitary :
    (conjugateSectorIso.{w} symmetricLaws sectors i).inv = dagger (conjugateSectorIso.{w} symmetricLaws
      sectors i).hom := by
  change imageEmbedding.{w}.map (symmetricLaws.dualSectorIso sectors i).inv =
    dagger (imageEmbedding.{w}.map (symmetricLaws.dualSectorIso sectors i).hom)
  rw [symmetricLaws.dualSectorIso_unitary, imageEmbedding_dagger]

include unitorLaws in
theorem conjugateSector_involutive : symmetricLaws.dualSectorIndex sectors (symmetricLaws.dualSectorIndex
    sectors i) = i :=
  symmetricLaws.dualSectorIndex_involutive sectors unitorLaws i

end Wormholes.TracePairingData.CBU

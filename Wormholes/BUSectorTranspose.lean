module

public import Wormholes.BUHSFromConjugateSector
public import Wormholes.BUBarSupport

/-!
# The second factor in (7.58) by transposition

Using the transpose on Hilbert–Schmidt morphisms gives an
identification of ⟨⟨A|μ⟩⟩ with ℋ_{Ā}^{μ̄}. The identification
using the adjoint of the conjugate is given in BUSectorDaggerConjugate.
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
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index) (A : Obj)

/-- The μ̄-sector Hilbert space on Ā. -/
abbrev HomFromConjugateSector := HomFromSector.{w} sectors cylinders (symmetricLaws.dualSectorIndex sectors i)
    (kets.bar A)

/-- The unitary ⟨⟨A|μ⟩⟩ ≃ ℋ_{Ā}^{μ̄} given by transposition. -/
def sectorTranspose (unitorLaws : boundaryOps.UnitorLaws) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) (A : Obj) :
    HomToSector.{w} sectors cylinders i A ≃ₗᵢ[ℂ] HomFromConjugateSector.{w} symmetricLaws sectors i A :=
  ((toHSToSector.{w} sectors cylinders i A).trans (transposeOnHSToSector symmetricLaws unitorLaws sectors i
    A)).trans
    (dualSectorEquiv.{w} symmetricLaws sectors i (kets.bar A)).symm

theorem sectorTranspose_apply (y : HomToSector.{w} sectors cylinders i A) :
    (dualSectorEquiv symmetricLaws sectors i (kets.bar A) (sectorTranspose symmetricLaws unitorLaws sectors
      i A y)).val =
      transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj (toHSToSector sectors cylinders
        i A y).val := by
  rw [sectorTranspose, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The scale factors from the two projection kets cancel. -/
theorem sectorTranspose_ket (y : HomToSector.{w} sectors cylinders i A) :
    (symmetricLaws.dualHSProjector (repHSProjector cylinders sectors i)).outKet
      ((symmetricLaws.dualSectorIso sectors i).inv ≫ compressFromSector sectors cylinders (sectorTranspose
        symmetricLaws unitorLaws sectors i A y)) =
      transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj (bordisms.dagger partitionFunction
        ((repHSProjector cylinders sectors i).outKet
        (compressToSectorDagger sectors cylinders y))) := by
  have h := sectorTranspose_apply symmetricLaws unitorLaws sectors i A y
  erw [dualSectorEquiv_val, toHSToSector_compressToSectorDagger, map_smul (transposeOverlap symmetricLaws
    partitionFunction A (sectors.rep i).obj)] at h
  exact smul_right_injective _ (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i))) h

end Wormholes.TracePairingData.CBU

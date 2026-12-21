module

public import Wormholes.BUOverlapTranspose
public import Wormholes.BUHSToSector

/-!
# Transposition and the projector onto μ̄

Transposition takes Pz = z to the right support equation for the
transpose of P. The converse uses injectivity of transposition.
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

include unitorLaws in
theorem transposeOverlap_support (z : bordisms.HSHom partitionFunction A (sectors.rep i).obj) :
    transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj z ∈
        projSpace (regularR partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.transposeEnd
          partitionFunction (sectors.rep i).obj
          (repHSProjector cylinders sectors i).ket) (kets.bar A)) ↔ z ∈ HSToSector sectors cylinders i A := by
  rw [mem_projSpace, mem_HSToSector]
  change compose partitionFunction traceFolds _ _ _ (transposeOverlap symmetricLaws partitionFunction A
    (sectors.rep i).obj z)
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction _ (repHSProjector cylinders sectors i).ket) =
      _ ↔ _
  rw [← transposeOverlap_left symmetricLaws unitorLaws, (transposeOverlap symmetricLaws partitionFunction A
    (sectors.rep i).obj).injective.eq_iff]

/-- Restrict the geometric unitary to the two closed support spaces. -/
def transposeOnHSToSector (unitorLaws : boundaryOps.UnitorLaws) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) (A : Obj) :
    HSToSector sectors cylinders i A ≃ₗᵢ[ℂ]
      projSpace (regularR partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.transposeEnd
        partitionFunction (sectors.rep i).obj
        (repHSProjector cylinders sectors i).ket) (kets.bar A)) where
  toFun x := ⟨transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj x.val,
    (transposeOverlap_support symmetricLaws unitorLaws sectors i A x.val).mpr x.property⟩
  invFun y := ⟨(transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj).symm y.val, by
    apply (transposeOverlap_support symmetricLaws unitorLaws sectors i A _).mp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext ((transposeOverlap symmetricLaws partitionFunction A (sectors.rep
    i).obj).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((transposeOverlap symmetricLaws partitionFunction A (sectors.rep
    i).obj).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (transposeOverlap symmetricLaws partitionFunction A (sectors.rep
    i).obj) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (transposeOverlap symmetricLaws partitionFunction A (sectors.rep
    i).obj) c x.val)
  norm_map' x := (transposeOverlap symmetricLaws partitionFunction A (sectors.rep i).obj).norm_map x.val

theorem transposeOnHSToSector_val (x : HSToSector sectors cylinders i A) :
    (transposeOnHSToSector symmetricLaws unitorLaws sectors i A x).val = transposeOverlap symmetricLaws
      partitionFunction A (sectors.rep i).obj x.val := rfl

end Wormholes.TracePairingData.CBU

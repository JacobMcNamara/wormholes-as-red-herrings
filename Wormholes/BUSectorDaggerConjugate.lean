module

public import Wormholes.BUOverlapConjugation
public import Wormholes.BUBarAction

/-!
# The second factor in (7.58) from the adjoint of the conjugate

The linear map |N⟩ ↦ |N̄†⟩ takes the projector onto the μ-sector
to the transposed projector. Restriction to its image identifies
⟨⟨A|μ⟩⟩ with ℋ_{Ā}^{μ̄}. This is the identification used by
`twoSidedDecomposition`.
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

theorem daggerConjugate_support (z : bordisms.HSHom partitionFunction A (sectors.rep i).obj) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep i).obj z ∈
        projSpace (regularR partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.transposeEnd
          partitionFunction (sectors.rep i).obj
          (repHSProjector cylinders sectors i).ket) (kets.bar A)) ↔ z ∈ HSToSector sectors cylinders i A := by
  rw [mem_projSpace, mem_HSToSector]
  change compose partitionFunction traceFolds _ _ _ (daggerConjugate symmetricLaws unitorLaws partitionFunction
    traceFolds A (sectors.rep i).obj z)
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction _ (repHSProjector cylinders sectors i).ket) =
      _ ↔ _
  rw [← daggerConjugate_end symmetricLaws unitorLaws partitionFunction traceFolds, ← daggerConjugate_comp,
    (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep
      i).obj).injective.eq_iff]

def daggerConjugateOnHSToSector (unitorLaws : boundaryOps.UnitorLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index) (A : Obj) :
    HSToSector sectors cylinders i A ≃ₗᵢ[ℂ] HSFromDualSector symmetricLaws sectors i (kets.bar A) where
  toFun x := ⟨daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep i).obj x.val,
    (daggerConjugate_support symmetricLaws unitorLaws sectors i A x.val).mpr x.property⟩
  invFun y := ⟨(daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep
    i).obj).symm y.val, by
    apply (daggerConjugate_support symmetricLaws unitorLaws sectors i A _).mp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext ((daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A
    (sectors.rep i).obj).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A
    (sectors.rep i).obj).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A
    (sectors.rep i).obj) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds
    A (sectors.rep i).obj) c x.val)
  norm_map' x := (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep
    i).obj).norm_map x.val

def sectorDaggerConjugate (unitorLaws : boundaryOps.UnitorLaws) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) (A : Obj) :
    HomToSector.{w} sectors cylinders i A ≃ₗᵢ[ℂ] HomFromConjugateSector.{w} symmetricLaws sectors i A :=
  ((toHSToSector.{w} sectors cylinders i A).trans (daggerConjugateOnHSToSector symmetricLaws unitorLaws
    sectors i A)).trans
    (dualSectorEquiv.{w} symmetricLaws sectors i (kets.bar A)).symm

theorem sectorDaggerConjugate_apply (y : HomToSector.{w} sectors cylinders i A) :
    (dualSectorEquiv symmetricLaws sectors i (kets.bar A) (sectorDaggerConjugate symmetricLaws unitorLaws
      sectors i A y)).val =
      daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep i).obj
        (toHSToSector sectors cylinders i A y).val := by
  rw [sectorDaggerConjugate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem sectorDaggerConjugate_ket (y : HomToSector.{w} sectors cylinders i A) :
    (symmetricLaws.dualHSProjector (repHSProjector cylinders sectors i)).outKet
      ((symmetricLaws.dualSectorIso sectors i).inv ≫ compressFromSector sectors cylinders
        (sectorDaggerConjugate symmetricLaws unitorLaws sectors i A y)) =
      hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds (sectors.rep i).obj A
        ((repHSProjector cylinders sectors i).outKet (compressToSectorDagger sectors cylinders y)) := by
  have h := sectorDaggerConjugate_apply symmetricLaws unitorLaws sectors i A y
  erw [dualSectorEquiv_val, toHSToSector_compressToSectorDagger,
    map_smul (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A (sectors.rep i).obj),
      daggerConjugate_dagger] at h
  exact smul_right_injective _ (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i))) h

end Wormholes.TracePairingData.CBU

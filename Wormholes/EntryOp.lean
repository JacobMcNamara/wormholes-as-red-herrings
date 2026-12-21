module

public import Wormholes.FusionOpCross
public import Wormholes.BasisExchange
public import Wormholes.PathRotation
public import Wormholes.TensoratorEntryPairing

/-!
# Transport of tensorator entries through each basis operation
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) =
    boundaryOps.ident (disjointUnion.obj A B))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : insertions.GradedBasis twistLaws)
  (entryIndex : symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex.sectorPair ∈ s)
  {O V : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => insertions.diagrams.kernelSpan cylinders dIntegral insertions.resolution
local notation "ρ" => insertions.diagrams.refOp cylinders dIntegral insertions.resolution
local notation "w" => repHSProjector cylinders sectors

/-- The operator for one tensorator entry at an object O with an HS projector.
The specialization used for the moments has O = ∅. -/
def entryOp : 𝓥 O →ₗ[ℂ] 𝓥 O :=
  let b := entryIndex.sectorPair
  let l := symmetricLaws.outputSector sectors b.1 b.2 entryIndex.row.1
  let left := insertions.basisAction unitorLaws b.1 (symmetricLaws.sectorsInEquations_left sectors b he)
    entryIndex.col.1
  let right := insertions.basisAction unitorLaws b.2 (symmetricLaws.sectorsInEquations_right sectors b he)
    entryIndex.col.2
  let output := insertions.basisAction unitorLaws l (symmetricLaws.sectorsInEquations_output sectors b he
    entryIndex.row.1) entryIndex.row.2
  left.fusionOp right output (w b.1) (w b.2) (w l) o insertions.resolution
    ((symmetricLaws.resolution sectors b.1 b.2).incl entryIndex.row.1)

theorem entryOp_vec (p : insertions.IndexAtBase) :
    insertions.entryOp unitorLaws entryIndex he (insertions.hsProjector insertions.empty)
      (insertions.diagrams.vec cylinders dIntegral insertions.resolution p) =
    insertions.diagrams.vec cylinders dIntegral insertions.resolution ((insertions.pairAt unitorLaws
      entryIndex).forward p) := by
  rw [insertions.pairAt_active unitorLaws entryIndex he]
  exact TensorInsertion.fusionOp_vec _ _ _ _ _ _ _ _ _ _

theorem entryOp_natural (v : V.HSProjector) (f : O ⟶ V) (x : 𝓥 O) :
    insertions.entryOp unitorLaws entryIndex he v (ρ f x) = ρ f (insertions.entryOp unitorLaws entryIndex
      he o x) := by
  unfold entryOp
  exact TensorInsertion.fusionOp_natural _ _ _ _ _ _ _ _ _ _ _ _

variable (i : sectors.Index) (h : i ∈ symmetricLaws.sectorsInEquations sectors s)

private theorem entry_sign :
    symmetricLaws.exchangeSign sectors twistLaws (symmetricLaws.outputSector sectors entryIndex.sectorPair.1
      entryIndex.sectorPair.2 entryIndex.row.1) i =
    symmetricLaws.exchangeSign sectors twistLaws entryIndex.sectorPair.1 i * symmetricLaws.exchangeSign
      sectors twistLaws entryIndex.sectorPair.2 i := by
  rw [symmetricLaws.exchangeSign_comm sectors twistLaws _ i, symmetricLaws.exchangeSign_fusion,
    symmetricLaws.exchangeSign_comm sectors twistLaws i entryIndex.sectorPair.1,
      symmetricLaws.exchangeSign_comm sectors twistLaws i entryIndex.sectorPair.2]

private theorem entry_sign_ne :
    symmetricLaws.exchangeSign sectors twistLaws entryIndex.sectorPair.1 i * symmetricLaws.exchangeSign
      sectors twistLaws entryIndex.sectorPair.2 i ≠ 0 := by
  rw [← entry_sign twistLaws entryIndex i]
  intro hz
  have heq := symmetricLaws.exchangeSign_sq sectors twistLaws (symmetricLaws.outputSector sectors
    entryIndex.sectorPair.1 entryIndex.sectorPair.2 entryIndex.row.1) i
  simp [hz] at heq

include tri hi hp hh ha

theorem entryOp_take (a : FiberIndex cylinders sectors i) (x : 𝓥 (symmetricLaws.prod (sectors.rep i) O)) :
    insertions.entryOp unitorLaws entryIndex he o ((insertions.basisAction unitorLaws i h a).insertionAdjoint
      (w i) o insertions.resolution x) =
    (insertions.basisAction unitorLaws i h a).insertionAdjoint (w i) o insertions.resolution
      (insertions.entryOp unitorLaws entryIndex he (symmetricLaws.prodHSProjector (w i) o) x) := by
  let b := entryIndex.sectorPair
  let l := symmetricLaws.outputSector sectors b.1 b.2 entryIndex.row.1
  have hf := insertions.basisAction_orthonormal unitorLaws ha.orthonormal
  have hx := insertions.basis_exchanges unitorLaws twistLaws tri hi hh ha
  let hl := symmetricLaws.sectorsInEquations_output sectors b he entryIndex.row.1
  let h₁ := symmetricLaws.sectorsInEquations_left sectors b he
  let h₂ := symmetricLaws.sectorsInEquations_right sectors b he
  have hs := hx l hl i h
  rw [entry_sign twistLaws entryIndex i] at hs
  exact (hf b.1 h₁).fusion_take (hf b.2 h₂) (hf i h) (insertions.basisAction unitorLaws l hl entryIndex.row.2)
    (w l) o insertions.resolution (hx b.1 h₁ i h) (hx b.2 h₂ i h) (hs entryIndex.row.2)
    (entry_sign_ne twistLaws entryIndex i) unitorLaws (symmetricLaws.headCoherence_of_hexagon unitorLaws tri
      hp hh)
    entryIndex.col.1 entryIndex.col.2 a ((symmetricLaws.resolution sectors b.1 b.2).incl entryIndex.row.1) x

theorem entryOp_insertFactor (a : FiberIndex cylinders sectors i) (x : 𝓥 O) :
    insertions.entryOp unitorLaws entryIndex he (symmetricLaws.prodHSProjector (w i) o)
      ((insertions.basisAction unitorLaws i h a).insertionOp (w i) o insertions.resolution x) =
    (insertions.basisAction unitorLaws i h a).insertionOp (w i) o insertions.resolution (insertions.entryOp
      unitorLaws entryIndex he o x) := by
  let b := entryIndex.sectorPair
  let l := symmetricLaws.outputSector sectors b.1 b.2 entryIndex.row.1
  have hf := insertions.basisAction_orthonormal unitorLaws ha.orthonormal
  have hx := insertions.basis_exchanges unitorLaws twistLaws tri hi hh ha
  let hl := symmetricLaws.sectorsInEquations_output sectors b he entryIndex.row.1
  let h₁ := symmetricLaws.sectorsInEquations_left sectors b he
  let h₂ := symmetricLaws.sectorsInEquations_right sectors b he
  have hs := hx l hl i h
  rw [entry_sign twistLaws entryIndex i] at hs
  exact (hf b.1 h₁).fusion_insertFactor (hf b.2 h₂) (hf i h) (insertions.basisAction unitorLaws l hl
    entryIndex.row.2)
    (w l) o insertions.resolution (hx b.1 h₁ i h) (hx b.2 h₂ i h) (hs entryIndex.row.2)
    (entry_sign_ne twistLaws entryIndex i) unitorLaws (symmetricLaws.headCoherence_of_hexagon unitorLaws tri
      hp hh)
    entryIndex.col.1 entryIndex.col.2 a ((symmetricLaws.resolution sectors b.1 b.2).incl entryIndex.row.1) x


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData

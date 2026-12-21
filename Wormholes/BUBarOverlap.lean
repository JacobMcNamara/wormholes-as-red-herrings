module

public import Wormholes.BUSectorDaggerConjugate
public import Wormholes.BUOverlapKet
public import Wormholes.OrthogonalHilbertRelabel

/-!
# The two-sided decomposition (7.58)

Identify the second factor ⟨⟨A|μ⟩⟩ with ℋ_{Ā}^{μ̄} and identify
𝒞_BU^HS(A → B) with ℋ_{B ⊔ Ā} by the ket bordism. This gives

    ⨁_μ ℋ_B^μ ⊗ ℋ_{Ā}^{μ̄} ≃ ℋ_{B ⊔ Ā}.

The action on pairs of half-ER bridges determines this unitary.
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
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (A B : Obj)

open scoped Classical

/-- The Hilbert sum in the last expression of the two-sided decomposition. -/
abbrev barOverlapSum :=
  lp (fun i => HilbertTensor (HomFromSector.{w} sectors cylinders i B)
    (HomFromConjugateSector.{w} symmetricLaws sectors i A)) 2

/-- Identify ⟨⟨A|μ⟩⟩ with ℋ_{Ā}^{μ̄} in every summand. -/
def barCoordinates (unitorLaws : boundaryOps.UnitorLaws) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (A B : Obj) :
    overlapSum.{w} sectors cylinders A B ≃ₗᵢ[ℂ] barOverlapSum.{w} symmetricLaws sectors A B :=
  relabelSecond (fun i => HomFromSector.{w} sectors cylinders i B)
    (F := fun i => HomToSector.{w} sectors cylinders i A) (targetSpaces := fun i =>
      HomFromConjugateSector.{w} symmetricLaws sectors i A)
    (fun i => sectorDaggerConjugate.{w} symmetricLaws unitorLaws sectors i A)

theorem barCoordinates_pure (i : sectors.Index) (x : HomFromSector.{w} sectors cylinders i B)
    (y : HomToSector.{w} sectors cylinders i A) :
    barCoordinates symmetricLaws unitorLaws sectors A B (lp.single 2 i (HilbertTensor.pure x y)) =
      lp.single 2 i (HilbertTensor.pure x (sectorDaggerConjugate symmetricLaws unitorLaws sectors i A y)) :=
  relabelSecond_pure (fun j => HomFromSector.{w} sectors cylinders j B)
    (F := fun j => HomToSector.{w} sectors cylinders j A) (targetSpaces := fun j =>
      HomFromConjugateSector.{w} symmetricLaws sectors j A)
    (fun j => sectorDaggerConjugate.{w} symmetricLaws unitorLaws sectors j A) i x y

/-- The unitary in (7.58) from the direct sum to ℋ_{B ⊔ Ā}. -/
def twoSidedDecomposition (unitorLaws : boundaryOps.UnitorLaws) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (A B : Obj) :
    barOverlapSum.{w} symmetricLaws sectors A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert :=
  (barCoordinates.{w} symmetricLaws unitorLaws sectors A B).symm.trans (geometricOverlap sectors kets A B)

theorem twoSidedDecomposition_comparison (x : overlapSum.{w} sectors cylinders A B) :
    twoSidedDecomposition symmetricLaws unitorLaws sectors A B (barCoordinates symmetricLaws unitorLaws
      sectors A B x) =
      geometricOverlap sectors kets A B x := by
  rw [twoSidedDecomposition, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem twoSidedDecomposition_pure (i : sectors.Index) (x : HomFromSector.{w} sectors cylinders i B)
    (y : HomFromConjugateSector.{w} symmetricLaws sectors i A) :
    twoSidedDecomposition symmetricLaws unitorLaws sectors A B (lp.single 2 i (HilbertTensor.pure x y)) =
      universalKetUnitary kets partitionFunction A B (pairHalfERBridges sectors cylinders A B i x
        ((sectorDaggerConjugate symmetricLaws unitorLaws sectors i A).symm y)) := by
  obtain ⟨z, rfl⟩ := (sectorDaggerConjugate symmetricLaws unitorLaws sectors i A).surjective y
  rw [← barCoordinates_pure, twoSidedDecomposition_comparison, geometricOverlap_pure,
    LinearIsometryEquiv.symm_apply_apply]

/-- The formula on single pure tensors determines the entire operator. -/
theorem twoSidedDecomposition_unique
    (V : barOverlapSum.{w} symmetricLaws sectors A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert)
    (h : ∀ i (x : HomFromSector.{w} sectors cylinders i B) (y : HomFromConjugateSector.{w} symmetricLaws
      sectors i A),
      V (lp.single 2 i (HilbertTensor.pure x y)) =
        universalKetUnitary kets partitionFunction A B (pairHalfERBridges sectors cylinders A B i x
          ((sectorDaggerConjugate symmetricLaws unitorLaws sectors i A).symm y))) :
    V = twoSidedDecomposition symmetricLaws unitorLaws sectors A B := by
  refine singlePureTensor_ext (fun i => HomFromSector.{w} sectors cylinders i B) (F := fun i =>
    HomFromConjugateSector.{w} symmetricLaws sectors i A)
    (U := V) (V := twoSidedDecomposition.{w} symmetricLaws unitorLaws sectors A B) ?_
  intro i x y
  exact (h i x y).trans (twoSidedDecomposition_pure symmetricLaws unitorLaws sectors A B i x y).symm

end Wormholes.TracePairingData.CBU

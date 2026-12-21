module

public import Wormholes.BUThermofield
public import Wormholes.TFDCylinderBasis

/-!
# Energy eigenvectors on 𝒵(ιA)

Use the unitary 𝒵(ιA) ≃ ℋ̃_A of (9.10) to transport the common
eigenbasis of the operators Ĉ_A(β), β > 0.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 195000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (tensorators : symmetricLaws.TensoratorMatrices sectors)
  (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws)
variable {A B : Obj}

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 restrictedPair extendedUnitaryAtEmpty


attribute [local irreducible] cylinderVector

private theorem pull_energy_basis {L M ι : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (u : L ≃ₗᵢ[ℂ] M) (D : ℝ → L →L[ℂ] L) (D' : ℝ → M →L[ℂ] M)
    (h : ∀ t x, u (D t x) = D' t (u x))
    (v : HilbertBasis ι ℂ M) (r : ι → ℝ)
    (hv : ∀ i t, 0 < t → D' t (v i) = (Real.exp (-t * r i) : ℂ) • v i) :
    ∃ b : HilbertBasis ι ℂ L, ∀ i t, 0 < t → D t (b i) = (Real.exp (-t * r i) : ℂ) • b i := by
  let b : HilbertBasis ι ℂ L := ⟨u.trans v.repr⟩
  have hb (i : ι) : u (b i) = v i := u.apply_symm_apply (v i)
  refine ⟨b, fun i t ht => u.injective ?_⟩
  rw [h, map_smul, hb, hv i t ht]

include hT in
theorem extended_energy_basis (A : Obj) :
    ∃ (I : Set (sectors.extendedHilbert cylinders A)) (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A])))
      (r : I → ℝ), ∀ i t, 0 < t → 𝒵map b[cylinders.cyl A t] (v i) = (Real.exp (-t * r i) : ℂ) • v i := by
  let M := symmetricLaws.fiberTheory sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws tensorators
    hT
  obtain ⟨I, v, r, hv⟩ := (M.realization symmetricLaws.toGluingIdentities.isomorphismsOnCylinders).toQFTWithCylinderIdentities.energy_basis A
  obtain ⟨k, hk⟩ := pull_energy_basis (extendedBoundary.{w} sectors cylinders A)
    (fun t => 𝒵map b[cylinders.cyl A t]) (fun t => sectors.fiberOp cylinders (cylinders.cyl A t))
    (fun t x => extendedBoundary_op sectors (cylinders.cyl A t) x) v r hv
  exact ⟨I, k, r, hk⟩

end Wormholes.TracePairingData.CBU

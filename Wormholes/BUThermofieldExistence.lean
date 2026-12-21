module

public import Wormholes.BUTFDDetermination
public import Wormholes.BUExtendedCoherence
public import Wormholes.BUExtendedAntiunitaryPivots
public import Wormholes.BUExtendedAntiunitaryDouble

/-!
# Coherent reconstruction and the canonical TFD on every boundary

A single solution of the sector equations suffices for all objects and
positive inverse temperatures. For each β > 0 the displayed
sum characterizes the antiunitary uniquely. The literal square has a
separate, necessary and sufficient geometric test.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 310000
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

theorem exists_extendedTFD (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) :
    ∃ (params : symmetricLaws.TensoratorMatrices sectors) (hD : params ∈ symmetricLaws.coherentTensorators
      sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws),
      ExtendedCoherence.{w} symmetricLaws boundaryGeometry sectors params ∧
      ∀ A : Obj, ∃ (I : Set (sectors.extendedHilbert cylinders A))
        (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A]))) (energy : I → ℝ),
        (∀ i t, 0 < t → 𝒵map b[cylinders.cyl A t] (v i) = (Real.exp (-t * energy i) : ℂ) • v i) ∧
        ∀ β : ℝ, 0 < β →
          ∀ J : 𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{w}.obj d[kets.bar A]),
          HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
            (restrictedPair symmetricLaws sectors params A (kets.bar A)).pure (v i) (J (v i)))
            (cylinderVector sectors spatial cylinders kets A (β / 2)) ↔ J =
              extended𝒯 symmetricLaws boundaryGeometry sectors params hD A := by
  obtain ⟨params, hD, hd⟩ := exists_extendedCoherence.{w} symmetricLaws boundaryGeometry sectors hs
  refine ⟨params, hD, hd, fun A => ?_⟩
  obtain ⟨I, v, r, hr⟩ := extended_energy_basis.{w} symmetricLaws boundaryGeometry sectors params hD A
  exact ⟨I, v, r, hr, extendedTFD_iff symmetricLaws boundaryGeometry sectors params hD A v r hr⟩

end Wormholes.TracePairingData.CBU

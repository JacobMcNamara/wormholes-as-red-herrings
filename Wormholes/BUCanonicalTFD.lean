module

public import Wormholes.BUEnergyBasis

/-!
# The thermofield double of the reconstructed QFT (5.13)

For t > 0 and any orthonormal basis (vᵢ), the state |C_A(t)⟩
is the sum of Ĉ_A(t)vᵢ ⊗ 𝒯̂_A vᵢ. Taking t = β/2 and a common
energy eigenbasis gives |TFD_β⟩, with the same 𝒯̂_A for all β > 0.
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

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
local notation "π₀" => restrictedPair symmetricLaws sectors tensorators

attribute [local irreducible] cylinderVector

theorem extendedTFD_hasSum (A : Obj) {I : Type*} (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A])))
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun i => (π₀ A (kets.bar A)).pure (𝒵map b[cylinders.cyl A t] (v i)) (𝒯̂ A (v i)))
      (cylinderVector sectors spatial cylinders kets A t) :=
  (π₀ A (kets.bar A)).tfd_hasSum (𝒯̂ A) (𝒵map b[cylinders.cyl A t]) v
    (cylinderVector sectors spatial cylinders kets A t) (extended𝒯_coefficient symmetricLaws boundaryGeometry
      sectors tensorators hT A t ht)

include hT in
theorem extendedTFD_norm_sq (A : Obj) {I : Type*} (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A])))
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun i => ‖𝒵map b[cylinders.cyl A t] (v i)‖ ^ 2)
      (‖cylinderVector.{w} sectors spatial cylinders kets A t‖ ^ 2) :=
  (π₀ A (kets.bar A)).tfd_norm_sq (𝒯̂ A) (𝒵map b[cylinders.cyl A t]) v
    (cylinderVector sectors spatial cylinders kets A t) (extended𝒯_coefficient symmetricLaws boundaryGeometry
      sectors tensorators hT A t ht)

theorem extendedTFD (A : Obj) :
    ∃ (I : Set (sectors.extendedHilbert cylinders A)) (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A])))
      (energy : I → ℝ),
      (∀ i t, 0 < t → 𝒵map b[cylinders.cyl A t] (v i) = (Real.exp (-t * energy i) : ℂ) • v i) ∧
      ∀ β : ℝ, 0 < β →
        HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
          (π₀ A (kets.bar A)).pure (v i) (𝒯̂ A (v i))) (cylinderVector sectors spatial cylinders kets A
            (β / 2)) := by
  obtain ⟨I, v, energy, hv⟩ := extended_energy_basis.{w} symmetricLaws boundaryGeometry sectors tensorators hT A
  refine ⟨I, v, energy, hv, fun β hβ => ?_⟩
  exact (π₀ A (kets.bar A)).tfd_diagonal (𝒯̂ A) (𝒵map b[cylinders.cyl A (β / 2)]) v
    (cylinderVector sectors spatial cylinders kets A (β / 2)) (extended𝒯_coefficient symmetricLaws
      boundaryGeometry sectors tensorators hT A _ (half_pos hβ))
    (fun i => (Real.exp (-(β / 2) * energy i) : ℂ)) (fun i => hv i _ (half_pos hβ))

end Wormholes.TracePairingData.CBU

module

public import Wormholes.BUCanonicalTFD
public import Wormholes.TFDDetermination

/-!
# The expansion of |TFD_β⟩ at one β > 0 determines 𝒯̂_A

Given a common energy eigenbasis, an antiunitary satisfies (5.13)
for the state |C_A(β/2)⟩ exactly when it is 𝒯̂_A. The argument uses
injectivity of the cylinder operator. Its inverse need not be bounded.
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
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 restrictedPair extendedUnitaryAtEmpty

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
local notation "π₀" => restrictedPair symmetricLaws sectors tensorators

attribute [local irreducible] cylinderVector

theorem extendedCylinder_injective (spatial : bordisms.SpatialData) (A : Obj) (t : ℝ) (ht : 0 < t) :
    Function.Injective (𝒵map (embedding.{w}.map (vNOfBordism partitionFunction traceFolds (cylinders.cyl A
      t)))) := by
  intro x y h
  apply (boundaryEquiv A).injective
  apply (sectors.fiberEvolution cylinders spatial).cylinder_injective A t ht
  exact (extendedBoundary_op sectors (cylinders.cyl A t) x).symm.trans
    ((congrArg (boundaryEquiv A) h).trans (extendedBoundary_op sectors (cylinders.cyl A t) y))

theorem extendedTFD_iff (A : Obj) {I : Type*}
    (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A]))) (energy : I → ℝ)
    (hv : ∀ i t, 0 < t → 𝒵map b[cylinders.cyl A t] (v i) = (Real.exp (-t * energy i) : ℂ) • v i)
    (β : ℝ) (hβ : 0 < β)
    (J : 𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{w}.obj d[kets.bar A])) :
    HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
      (π₀ A (kets.bar A)).pure (v i) (J (v i))) (cylinderVector sectors spatial cylinders kets A (β / 2)) ↔
        J = 𝒯̂ A :=
  (π₀ A (kets.bar A)).tfd_diagonal_iff (𝒯̂ A) J (𝒵map b[cylinders.cyl A (β / 2)]) v
    (cylinderVector sectors spatial cylinders kets A (β / 2))
    (extendedCylinder_injective sectors spatial A _ (half_pos hβ))
    (extended𝒯_coefficient symmetricLaws boundaryGeometry sectors tensorators hT A _ (half_pos hβ))
    (fun i => (Real.exp (-(β / 2) * energy i) : ℂ)) (fun i => hv i _ (half_pos hβ))

end Wormholes.TracePairingData.CBU

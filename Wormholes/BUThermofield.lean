module

public import Wormholes.BUExtendedAntiunitary
public import Wormholes.BURestrictedPair
public import Wormholes.TFDExpansion

/-!
# The thermofield double and 𝒯̂_B

For t > 0 apply 𝒵 to the ket bordism of C_B(t) and evaluate at
1 ∈ 𝒵(∅) ≃ ℂ. With t = β/2 this gives |TFD_β⟩ in (5.13).
The comparison with ℋ̃_{B ⊔ B̄} gives the matrix elements of 𝒯̂_B
of (4.11).
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 165000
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

def cylinderVector (spatial : bordisms.SpatialData) {disjointUnion : bordisms.TensorData} (cylinders :
    bordisms.CylinderSemigroup)
    (kets : KetBordisms spatial disjointUnion cylinders) (A : Obj) (t : ℝ) :
    extendedSpace sectors cylinders (embedding.{w}.obj (⟨disjointUnion.obj A (kets.bar A)⟩ :
      CBUvN bordisms partitionFunction traceFolds)) :=
  extendedMap sectors cylinders (embedding.map (vNOfBordism partitionFunction traceFolds (kets.ketBordism A A
    (cylinders.cyl A t))))
    ((extendedUnitaryAtEmpty.{w} sectors cylinders spatial).symm 1)

theorem cylinderVector_compare (A : Obj) (t : ℝ) :
    extendedBoundary.{w} sectors cylinders (disjointUnion.obj A (kets.bar A))
      (cylinderVector sectors spatial cylinders kets A t) =
      sectors.fiberOp cylinders (kets.ketBordism A A (cylinders.cyl A t))
        (sectors.emptyBasisTensor cylinders spatial) := by
  unfold cylinderVector
  simp only [extendedBoundary_op, extendedBoundary_one]

theorem extended𝒯_coefficient (A : Obj) (t : ℝ) (ht : 0 < t)
    (x y : 𝒵obj (embedding.{w}.obj d[A])) :
    inner ℂ ((π₀ A (kets.bar A)).pure y (𝒯̂ A x)) (cylinderVector sectors spatial cylinders kets A t) =
      inner ℂ y (𝒵map b[cylinders.cyl A t] x) := by
  refine ((boundaryEquiv (disjointUnion.obj A (kets.bar A))).inner_map_map _ _).symm.trans ?_
  refine Eq.trans ?_ ((boundaryEquiv A).inner_map_map y (𝒵map b[cylinders.cyl A t] x))
  simp only [restrictedPair_compare, extended𝒯_compare, cylinderVector_compare, extendedBoundary_op]
  exact directSum𝒯_coefficient symmetricLaws boundaryGeometry sectors tensorators hT A t ht (boundaryEquiv A x)
    (boundaryEquiv A y)

theorem extended𝒯_unique (A : Obj) (J : 𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{w}.obj
    d[kets.bar A]))
    (hJ : ∀ t > 0, ∀ x y, inner ℂ ((π₀ A (kets.bar A)).pure y (J x))
      (cylinderVector sectors spatial cylinders kets A t) =
      inner ℂ y (𝒵map b[cylinders.cyl A t] x)) : J = 𝒯̂ A :=
  (π₀ A (kets.bar A)).tfd_unique J (𝒯̂ A) (fun t => 𝒵map b[cylinders.cyl A t])
    (cylinderVector sectors spatial cylinders kets A) (extendedCylinder_strong sectors A) hJ
    (extended𝒯_coefficient symmetricLaws boundaryGeometry sectors tensorators hT A)

end Wormholes.TracePairingData.CBU

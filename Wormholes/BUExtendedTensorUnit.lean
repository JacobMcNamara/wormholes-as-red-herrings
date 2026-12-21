module

public import Wormholes.BUExtendedBoundary
public import Wormholes.BUExtendedSectorGrade
public import Wormholes.FiberParity

/-!
# The unitary 𝒵(ιA) ≃ ℋ̃_A, the grading and the unit at ∅

The same unitary intertwines the actions of bordisms, unitary
isomorphisms and the fermion parity operator.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 85000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "𝒵map" => extendedMap sectors cylinders

variable {A₀ B₀ : Obj}

local notation "boundaryEquiv" => extendedBoundary sectors cylinders

attribute [local irreducible] CBU.instCategory extendedMap completedTwist extendedBoundary

/-- The image of a bordism under (7.24). This map factors through
the quotient by null morphisms. -/
def vNOfBordism (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (f : bordisms.Hom A₀ B₀) :
    (⟨A₀⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B₀⟩ :=
  ⟨regularL partitionFunction traceFolds (bordisms.ket partitionFunction f),
    regularL_inBicommutant partitionFunction traceFolds _⟩

theorem extendedBoundary_op (f : bordisms.Hom A₀ B₀)
    (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A₀⟩ : CBUvN bordisms partitionFunction
      traceFolds))) :
    boundaryEquiv B₀ (𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds f)) x) =
      sectors.fiberOp cylinders f (boundaryEquiv A₀ x) :=
  extendedBoundary_natural sectors cylinders (A := A₀) (B := B₀) (vNOfBordism partitionFunction traceFolds f) x

theorem extendedBoundary_post (u : boundaryOps.Iso A₀ B₀)
    (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A₀⟩ : CBUvN bordisms partitionFunction
      traceFolds))) :
    boundaryEquiv B₀ (𝒵map (embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
      symmetricLaws.glue traceFolds u)) x) =
      sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue u (boundaryEquiv A₀ x) :=
  extendedBoundary_natural sectors cylinders (A := A₀) (B := B₀) (symmetricLaws.ketBoundaryIsos.postArrow
    partitionFunction symmetricLaws.glue traceFolds u) x

theorem extendedBoundary_grade (A : Obj)
    (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction
      traceFolds))) :
    boundaryEquiv A ((extendedGrade symmetricLaws boundaryGeometry sectors _).parity x) =
      (symmetricLaws.fiberGrade sectors boundaryGeometry.twistLaws A).parity (boundaryEquiv A x) :=
  (congrArg (boundaryEquiv A) (extendedGrade_embedding symmetricLaws boundaryGeometry sectors A x)).trans
    (extendedBoundary_post symmetricLaws sectors (boundaryOps.twist A) x)

theorem extendedBoundary_scalar (spatial : bordisms.SpatialData) (f : bordisms.Hom spatial.empty spatial.empty)
    (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨spatial.empty⟩ :
      CBUvN bordisms partitionFunction traceFolds))) :
    𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds f)) x = partitionFunction.ζ
      (spatial.closed f) • x := by
  apply (boundaryEquiv spatial.empty).injective
  rw [extendedBoundary_op, sectors.fiberOp_scalar, map_smul]
  rfl

def extendedUnitaryAtEmpty (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData) :
    extendedSpace sectors cylinders (embedding.{w}.obj (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction
      traceFolds)) ≃ₗᵢ[ℂ] ℂ :=
  (extendedBoundary.{w} sectors cylinders spatial.empty).trans (sectors.fiberEmptyUnitary cylinders spatial)

theorem extendedBoundary_one (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData) :
    extendedBoundary.{w} sectors cylinders spatial.empty ((extendedUnitaryAtEmpty sectors cylinders
      spatial).symm 1) = sectors.emptyBasisTensor cylinders spatial :=
  ((extendedBoundary.{w} sectors cylinders spatial.empty).apply_symm_apply _).trans
    (sectors.fiberEmptyUnitary_symm_one cylinders spatial)

theorem extendedGrade_empty (x : extendedSpace sectors cylinders (tensorUnit.{w} spatial partitionFunction
    traceFolds)) :
    (extendedGrade symmetricLaws boundaryGeometry sectors _).parity x = x := by
  rw [extendedGrade_apply, completedTwist_unit symmetricLaws boundaryGeometry sectors, extendedMap_id]
  rfl

end Wormholes.TracePairingData.CBU

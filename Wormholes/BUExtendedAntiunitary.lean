module

public import Wormholes.BUDirectSumAntiunitary
public import Wormholes.BUExtendedTensorUnit

/-!
# The antiunitary on the restriction of the completed functor

The comparison uses the same unitary as the tensor product, unit and grading
comparisons. Its square is computed as a map to the twice-conjugate
boundary. Which geometric identification realizes that map is a separate
question.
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
local notation "sumAntiunitary" => directSum𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] CBU.instCategory embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp

def extended𝒯 (A : Obj) : 𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{w}.obj d[kets.bar A]) :=
  ((boundaryEquiv A).trans (sumAntiunitary A)).trans (boundaryEquiv (kets.bar A)).symm

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

theorem extended𝒯_compare (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    boundaryEquiv (kets.bar A) (𝒯̂ A x) = sumAntiunitary A (boundaryEquiv A x) :=
  (boundaryEquiv (kets.bar A)).apply_symm_apply (sumAntiunitary A (boundaryEquiv A x))

attribute [local irreducible] extended𝒯

theorem extended𝒯_natural (f : bordisms.Hom A B) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map b[symmetricLaws.toGluingIdentities.presentation.conjugate.conj f] (𝒯̂ A x) =
    𝒯̂ B (𝒵map b[f] x) := by
  apply (boundaryEquiv (kets.bar B)).injective
  simp only [extendedBoundary_op, extended𝒯_compare]
  exact directSum𝒯_natural symmetricLaws boundaryGeometry sectors tensorators hT f (boundaryEquiv A x)

theorem extended𝒯_square (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒯̂ (kets.bar A) (𝒯̂ A x) =
      𝒵map (embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.double A))) x := by
  apply (boundaryEquiv (kets.bar (kets.bar A))).injective
  simp only [extended𝒯_compare, extendedBoundary_post]
  exact directSum𝒯_square symmetricLaws boundaryGeometry sectors tensorators hT A (boundaryEquiv A x)

attribute [local semireducible] CBU.instCategory

open Filter
open scoped Topology

theorem extendedCylinder_strong (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    Tendsto (fun t => 𝒵map b[cylinders.cyl A t] x) (𝓝[>] 0) (𝓝 x) := by
  have h := (boundaryEquiv A).symm.continuous.continuousAt.tendsto.comp (sectors.fiberOp_strong cylinders A
    (boundaryEquiv A x))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
  exact (congrArg (boundaryEquiv A).symm (extendedBoundary_op sectors (cylinders := cylinders)
    (cylinders.cyl A t) x).symm).trans
    ((boundaryEquiv A).symm_apply_apply _)

end Wormholes.TracePairingData.CBU

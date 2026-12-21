module

public import Wormholes.BUExtendedComparison
public import Wormholes.BUExtendedSquare
public import Wormholes.BUEmbeddingTensorSwap
public import Wormholes.FiberSwap

/-!
# Symmetry on objects ιA and ιB

Use 𝒵(ιA) ≃ ℋ̃_A and the monoidal structure of ι to transport the
symmetry equation from (9.10). The twist determines fermion parity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 235000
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
local notation "𝒵obj" => extendedSpace sectors cylinders

variable (tensorators : symmetricLaws.TensoratorMatrices sectors) {A B C V : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensor tensorMap extendedPair extendedGrade extendedBoundary

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "ι[" X "]" => embedding.obj d[X]

theorem extendedMap_homogeneous (f : X ⟶ Y) {p : Bool} {x : 𝒵obj X}
    (hx : (fermionGrading X).Homogeneous p x) : (fermionGrading Y).Homogeneous p (𝒵map f x) := by
  unfold Grading.Homogeneous at *
  rw [extendedGrade_natural, hx]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, map_neg]

theorem extendedBoundary_homogeneous (A : Obj) {p : Bool}
    {x : 𝒵obj (embedding.{w}.obj d[A])} (hx : (fermionGrading _).Homogeneous p x) :
    (symmetricLaws.fiberGrade sectors boundaryGeometry.twistLaws A).Homogeneous p (boundaryEquiv A x) := by
  unfold Grading.Homogeneous at *
  rw [← extendedBoundary_grade, hx]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, map_neg]

private theorem smul_under_composite {L M N : Type*}
    [NormedAddCommGroup L] [NormedSpace ℂ L] [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (f : L →L[ℂ] M) (g : M ≃ₗᵢ[ℂ] N)
    (x : L) (y : N) (h : g (f x) = y) (c : ℂ) : c • y = g (f (c • x)) := by
  simp only [map_smul, h]

theorem extendedPair_boundary_swap
    (hT : tensorators ∈ symmetricLaws.linearSolutions sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws)
    (A B : Obj) (p q : Bool) (x : 𝒵obj (embedding.{w}.obj d[A])) (y : 𝒵obj (embedding.{w}.obj d[B]))
    (hx : (fermionGrading _).Homogeneous p x) (hy : (fermionGrading _).Homogeneous q y) :
    𝒵map (tensorSwap symmetricLaws ι[A] ι[B]).hom ((π₀ ι[A] ι[B]).pure x y) =
      (if p && q then (-1 : ℂ) else 1) • (π₀ ι[B] ι[A]).pure y x := by
  apply extendedMap_iso_injective sectors (embeddingTensor symmetricLaws d[B] d[A])
  apply (boundaryEquiv (disjointUnion.obj B A)).injective
  have hs := extendedMap_square sectors _ _ _ _ (embeddingTensor_swap symmetricLaws d[A] d[B])
    ((π₀ ι[A] ι[B]).pure x y)
  refine (congrArg (boundaryEquiv (disjointUnion.obj B A)) hs).trans ?_
  refine (extendedBoundary_post symmetricLaws sectors (boundaryOps.swap A B)
    (𝒵map (embeddingTensor symmetricLaws d[A] d[B]).hom ((π₀ ι[A] ι[B]).pure x y))).trans ?_
  refine (congrArg (sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
    (boundaryOps.swap A B))
    (extendedPair_restrict symmetricLaws sectors tensorators A B x y)).trans ?_
  refine (symmetricLaws.fiberPure_swap sectors tensorators boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws hT A B p q (boundaryEquiv A x) (boundaryEquiv B y)
    (extendedBoundary_homogeneous symmetricLaws boundaryGeometry sectors A hx)
      (extendedBoundary_homogeneous symmetricLaws boundaryGeometry sectors B hy)).trans ?_
  exact smul_under_composite (𝒵map (embeddingTensor symmetricLaws d[B] d[A]).hom)
    (boundaryEquiv (disjointUnion.obj B A)) ((π₀ ι[B] ι[A]).pure y x)
      (symmetricLaws.fiberPure sectors tensorators B A (boundaryEquiv B y) (boundaryEquiv A x))
    (extendedPair_restrict symmetricLaws sectors tensorators B A y x) _

end Wormholes.TracePairingData.CBU

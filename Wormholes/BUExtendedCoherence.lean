module

public import Wormholes.BUExtendedBoundaryAssoc
public import Wormholes.BUExtendedAssocLift
public import Wormholes.BUExtendedPairUnit
public import Wormholes.BUExtendedPairSwap
public import Wormholes.BUCoherentTensorators
public import Wormholes.BUExtendedNormal

/-!
# Simultaneous coherence on the entire Hilbert space completion

For a common solution of the equations on the simple sectors, the
canonical comparison unitaries satisfy both unit identities, associativity,
and graded exchange. The last theorem obtains all four at once from the
geometric hypotheses and the contraction identity for cylinders.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 350000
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
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] extendedMap boundaryPair tensor tensorMap extendedPair extendedGrade extendedBoundary extendedUnitaryAtEmpty insertL insertR tensorAssoc

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "ι[" X "]" => embedding.obj d[X]

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

theorem extendedPair_assoc (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)
    (X Y V : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) (y : 𝒵obj Y) (z : 𝒵obj V) :
    𝒵map (tensorAssoc symmetricLaws X Y V).hom ((π₀ (X ⊠ Y) V).pure ((π₀ X Y).pure x y) z) =
      (π₀ X (Y ⊠ V)).pure x ((π₀ Y V).pure y z) :=
  extendedPair_assoc_of_boundary symmetricLaws sectors tensorators (extendedPair_boundary_assoc symmetricLaws
    boundaryGeometry sectors tensorators hT) X Y V x y z

/-- Coherence in the pure-vector formulation, for the fixed normal functor,
grading and identification at ∅, and the constructed tensor comparisons. -/
structure ExtendedCoherence : Prop where
  left : ∀ (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X),
    𝒵map (insertL symmetricLaws boundaryGeometry.unitorLaws X).hom x =
      (π₀ 𝕀 X).pure ((extendedUnitaryAtEmpty.{w} sectors cylinders spatial).symm 1) x
  right : ∀ (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X),
    𝒵map (insertR symmetricLaws boundaryGeometry.unitorLaws X).hom x =
      (π₀ X 𝕀).pure x ((extendedUnitaryAtEmpty.{w} sectors cylinders spatial).symm 1)
  assoc : ∀ (X Y V : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) (y : 𝒵obj Y) (z : 𝒵obj V),
    𝒵map (tensorAssoc symmetricLaws X Y V).hom ((π₀ (X ⊠ Y) V).pure ((π₀ X Y).pure x y) z) =
      (π₀ X (Y ⊠ V)).pure x ((π₀ Y V).pure y z)
  swap : ∀ (X Y : CBU.{w} bordisms partitionFunction traceFolds) (p q : Bool) (x : 𝒵obj X) (y : 𝒵obj Y),
    (fermionGrading X).Homogeneous p x → (fermionGrading Y).Homogeneous q y →
      𝒵map (tensorSwap symmetricLaws X Y).hom ((π₀ X Y).pure x y) =
        (if p && q then (-1 : ℂ) else 1) • (π₀ Y X).pure y x

theorem extendedCoherence_of_solution (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws) :
    ExtendedCoherence.{w} symmetricLaws boundaryGeometry sectors tensorators := by
  have hL : tensorators ∈ symmetricLaws.linearSolutions sectors boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws := by
    obtain ⟨hl,hr,hb,_⟩ := (symmetricLaws.mem_coherentTensorators_iff sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws tensorators).mp hT
    exact ⟨hl,hr,hb⟩
  exact ⟨extendedPair_unitL symmetricLaws boundaryGeometry sectors tensorators hL,
    extendedPair_unitR symmetricLaws boundaryGeometry sectors tensorators hL,
    extendedPair_assoc symmetricLaws boundaryGeometry sectors tensorators hT,
      extendedPair_swap symmetricLaws boundaryGeometry sectors tensorators hL⟩

theorem exists_extendedCoherence (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) :
    ∃ tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws, ExtendedCoherence.{w} symmetricLaws boundaryGeometry sectors tensorators := by
  obtain ⟨tensorators, hT⟩ := symmetricLaws.coherentTensorators_nonempty_of_cylinder_duality boundaryGeometry
    sectors hs
  exact ⟨tensorators, hT, extendedCoherence_of_solution symmetricLaws boundaryGeometry sectors tensorators hT⟩

end Wormholes.TracePairingData.CBU

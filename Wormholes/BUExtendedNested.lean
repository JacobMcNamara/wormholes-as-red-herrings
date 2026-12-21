module

public import Wormholes.BUExtendedComparison
public import Wormholes.BUExtendedSquare
public import Wormholes.BUEmbeddingTensorAssoc

/-!
# Evaluation of nested tensor comparisons on boundaries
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
  (symmetricLaws : boundaryOps.SymmetricLaws)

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

local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "ι[" X "]" => embedding.obj d[X]

theorem extendedMap_hex {L M : CBU.{w} bordisms partitionFunction traceFolds}
    (a : X ⟶ Y) (b : Y ⟶ L) (c : L ⟶ M) (r : X ⟶ X') (s : X' ⟶ Y') (t : Y' ⟶ M)
    (h : a ≫ b ≫ c = r ≫ s ≫ t) (x : 𝒵obj X) :
    𝒵map c (𝒵map b (𝒵map a x)) = 𝒵map t (𝒵map s (𝒵map r x)) := by
  have e₀ := extendedMap_square sectors a (b ≫ c) r (s ≫ t) h x
  rw [extendedMap_comp, extendedMap_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply] at e₀
  exact e₀

theorem extendedMap_whisker_injective (X : CBU.{w} bordisms partitionFunction traceFolds) (i : Y ≅ Y') :
    Function.Injective (𝒵map (𝟙 X ⊠ₘ i.hom)) := by
  have h : Function.LeftInverse (𝒵map (𝟙 X ⊠ₘ i.inv)) (𝒵map (𝟙 X ⊠ₘ i.hom)) := by
    intro x
    rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, ← tensorMap_comp, Iso.hom_inv_id,
      Category.id_comp, tensorMap_id, extendedMap_id_apply]
  exact h.injective

theorem extendedPair_restrict_via (A B : Obj)
    (f : X ⟶ ι[A]) (g : Y ⟶ ι[B]) (x : 𝒵obj X) (y : 𝒵obj Y) :
    boundaryEquiv (disjointUnion.obj A B) (𝒵map (embeddingTensor symmetricLaws d[A] d[B]).hom
      (𝒵map (f ⊠ₘ g) ((π₀ X Y).pure x y))) =
      symmetricLaws.fiberPure sectors tensorators A B (boundaryEquiv A (𝒵map f x))
        (boundaryEquiv B (𝒵map g y)) := by
  rw [extendedPair_natural]
  exact extendedPair_restrict symmetricLaws sectors tensorators A B _ _

end Wormholes.TracePairingData.CBU

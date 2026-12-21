module

public import Wormholes.BUExtendedBoundarySwap

/-!
# Super-symmetry of the tensor comparison on the entire completion

Project a pair onto every pair of ambient labels. Projectors preserve
degree by naturality of the geometric twist. The resulting identities
detect the original vectors by totality, including in infinite sums.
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
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensor tensorMap extendedPair extendedGrade extendedBoundary

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "ι[" X "]" => embedding.obj d[X]

private theorem extendedSwap_test (f : X ⟶ X') (g : Y ⟶ Y') (x : 𝒵obj X) (y : 𝒵obj Y) (c : ℂ)
    (hz : 𝒵map (tensorSwap symmetricLaws X' Y').hom ((π₀ X' Y').pure (𝒵map f x) (𝒵map g y)) =
      c • (π₀ Y' X').pure (𝒵map g y) (𝒵map f x)) :
    𝒵map (g ⊠ₘ f) (𝒵map (tensorSwap symmetricLaws X Y).hom ((π₀ X Y).pure x y)) =
      𝒵map (g ⊠ₘ f) (c • (π₀ Y X).pure y x) := by
  refine (extendedMap_square sectors (f ⊠ₘ g) (tensorSwap symmetricLaws X' Y').hom
    (tensorSwap symmetricLaws X Y).hom (g ⊠ₘ f) (tensorSwap_natural symmetricLaws f g)
      ((π₀ X Y).pure x y)).symm.trans ?_
  refine (congrArg (𝒵map (tensorSwap symmetricLaws X' Y').hom) (extendedPair_natural symmetricLaws sectors
    tensorators f g x y)).trans ?_
  refine hz.trans ?_
  rw [map_smul, extendedPair_natural]

theorem extendedPair_swap (hT : tensorators ∈ symmetricLaws.linearSolutions sectors boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws)
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) (p q : Bool) (x : 𝒵obj X) (y : 𝒵obj Y)
    (hx : (fermionGrading X).Homogeneous p x) (hy : (fermionGrading Y).Homogeneous q y) :
    𝒵map (tensorSwap symmetricLaws X Y).hom ((π₀ X Y).pure x y) =
      (if p && q then (-1 : ℂ) else 1) • (π₀ Y X).pure y x := by
  apply sub_eq_zero.mp
  apply extendedManifold_tensor_total symmetricLaws sectors Y X
  intro j i
  rw [← tensorMap_dagger, map_sub, sub_eq_zero]
  exact extendedSwap_test symmetricLaws sectors tensorators (dagger (X.summandToImage i))
    (dagger (Y.summandToImage j)) x y _
    (extendedPair_boundary_swap symmetricLaws boundaryGeometry sectors tensorators hT (X.ambient.summand i)
      (Y.ambient.summand j) p q _ _
      (extendedMap_homogeneous symmetricLaws boundaryGeometry sectors (dagger (X.summandToImage i)) hx)
      (extendedMap_homogeneous symmetricLaws boundaryGeometry sectors (dagger (Y.summandToImage j)) hy))

end Wormholes.TracePairingData.CBU

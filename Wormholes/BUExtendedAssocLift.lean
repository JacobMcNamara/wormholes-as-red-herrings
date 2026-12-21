module

public import Wormholes.BUExtendedComparison
public import Wormholes.BUExtendedSquare
public import Wormholes.BUExtendedTripleTotal
public import Wormholes.BUTensorCornerIso

/-!
# Extending the associativity equation from geometric boundaries

The adjoints of the label maps test equality on the right-associated
triple. Naturality carries the associator and both products through
each such test, leaving the equation on three embedded boundaries.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 345000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds) (tensorators : symmetricLaws.TensoratorMatrices sectors)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "E[" A "]" => embedding.obj d[A]
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local notation "π₀" => extendedPair symmetricLaws sectors tensorators

attribute [local irreducible] CBU.instCategory embedding extendedMap tensor tensorMap extendedPair tensorAssoc

private def pairVector (X Y : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) (y : 𝒵obj Y) :
    𝒵obj (X ⊠ Y) :=
  (π₀ X Y).pure x y


/-- Associativity is detected on triples of embedded boundaries. -/
theorem extendedPair_assoc_of_boundary
    (h : ∀ (A B C : Obj) (a : 𝒵obj (embedding.{w}.obj d[A]))
      (b : 𝒵obj (embedding.{w}.obj d[B])) (c : 𝒵obj (embedding.{w}.obj d[C])),
      𝒵map (tensorAssoc symmetricLaws E[A] E[B] E[C]).hom ((π₀ (E[A] ⊠ E[B]) E[C]).pure ((π₀ E[A] E[B]).pure
        a b) c) =
        (π₀ E[A] (E[B] ⊠ E[C])).pure a ((π₀ E[B] E[C]).pure b c))
    (X Y V : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) (y : 𝒵obj Y) (z : 𝒵obj V) :
    𝒵map (tensorAssoc symmetricLaws X Y V).hom ((π₀ (X ⊠ Y) V).pure ((π₀ X Y).pure x y) z) =
      (π₀ X (Y ⊠ V)).pure x ((π₀ Y V).pure y z) := by
  apply sub_eq_zero.mp
  apply extendedManifold_triple_total symmetricLaws sectors X Y V
  intro i j k
  rw [map_sub, sub_eq_zero]
  let f := dagger (X.summandToImage i)
  let g := dagger (Y.summandToImage j)
  let l := dagger (V.summandToImage k)
  have hs := extendedMap_square sectors (cylinders := cylinders)
    (X := (X ⊠ Y) ⊠ V) (V := (E[X.ambient.summand i] ⊠ E[Y.ambient.summand j] ⊠ E[V.ambient.summand k]))
    ((f ⊠ₘ g) ⊠ₘ l) (tensorAssoc symmetricLaws _ _ _).hom (tensorAssoc symmetricLaws X Y V).hom
    (f ⊠ₘ g ⊠ₘ l) (tensorAssoc_natural symmetricLaws f g l)
    ((π₀ (X ⊠ Y) V).pure ((π₀ X Y).pure x y) z)
  refine hs.symm.trans ?_
  simp only [extendedPair_natural]
  exact h (X.ambient.summand i) (Y.ambient.summand j) (V.ambient.summand k)
    (𝒵map f x) (𝒵map g y) (𝒵map l z)

end Wormholes.TracePairingData.CBU

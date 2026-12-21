module

public import Wormholes.BUExtendedTensorGram
public import Wormholes.BUExtendedTensorTotal
public import Wormholes.BUHilbertPairGram

/-!
# Unitary tensor comparison on the completed category

Extend the products prescribed by the boundary data on incoming
vectors. The product Gram kernel proves well-definedness and isometry.
The tensor of the two systems of compressed label maps proves totality.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 135000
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
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensor tensorMap

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

theorem incomingTensor_total (X Y : CBU.{w} bordisms partitionFunction traceFolds) (z : 𝒵obj (X ⊠ Y))
    (h : ∀ a b, inner ℂ (incomingTensor symmetricLaws sectors tensorators X Y a b) z = 0) : z = 0 := by
  apply extendedManifold_tensor_total symmetricLaws sectors X Y z
  intro i j
  exact extendedMap_pure_total sectors (X.summandToImage i ⊠ₘ Y.summandToImage j)
    (boundaryPair symmetricLaws sectors tensorators (X.ambient.summandObject i).obj (Y.ambient.summandObject
      j).obj)
    z (fun x y => h ⟨_, X.summandToImage i, x⟩ ⟨_, Y.summandToImage j, y⟩)

/-- A Hilbert tensor product for each pair of objects, with no atomicity
or finiteness hypothesis on either argument. -/
def extendedPair (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    HilbertPair (𝒵obj X) (𝒵obj Y) (𝒵obj (X ⊠ Y)) :=
  HilbertPair.ofGram (incomingVector sectors cylinders X) (incomingVector sectors cylinders Y)
    (incomingTensor symmetricLaws sectors tensorators X Y)
    (incomingVector_dense sectors cylinders X) (incomingVector_dense sectors cylinders Y)
    (incomingTensor_gram symmetricLaws sectors tensorators X Y) (incomingTensor_total symmetricLaws sectors
      tensorators X Y)

theorem extendedPair_incoming (a : Incoming sectors cylinders X) (b : Incoming sectors cylinders Y) :
    (extendedPair symmetricLaws sectors tensorators X Y).pure (incomingVector sectors cylinders X a)
      (incomingVector sectors cylinders Y b) =
      incomingTensor symmetricLaws sectors tensorators X Y a b :=
  HilbertPair.ofGram_pure (incomingVector sectors cylinders X) (incomingVector sectors cylinders Y)
    (incomingTensor symmetricLaws sectors tensorators X Y)
    (incomingVector_dense sectors cylinders X) (incomingVector_dense sectors cylinders Y)
    (incomingTensor_gram symmetricLaws sectors tensorators X Y) (incomingTensor_total symmetricLaws sectors
      tensorators X Y) a b

theorem extendedPair_natural (f : X ⟶ X') (g : Y ⟶ Y') (x : 𝒵obj X) (y : 𝒵obj Y) :
    𝒵map (f ⊠ₘ g) ((extendedPair symmetricLaws sectors tensorators X Y).pure x y) =
    (extendedPair symmetricLaws sectors tensorators X' Y').pure (𝒵map f x) (𝒵map g y) := by
  refine HilbertPair.ofGram_ext
    (incomingVector sectors cylinders X) (incomingVector sectors cylinders Y)
      (incomingTensor symmetricLaws sectors tensorators X Y)
    (incomingVector_dense sectors cylinders X) (incomingVector_dense sectors cylinders Y)
    (incomingTensor_gram symmetricLaws sectors tensorators X Y) (incomingTensor_total symmetricLaws sectors
      tensorators X Y)
    (extendedPair symmetricLaws sectors tensorators X' Y') (𝒵map f) (𝒵map g) (𝒵map (f ⊠ₘ g)) ?_ x y
  intro a b
  rw [← incomingTensor_post, ← incomingVector_post, ← incomingVector_post, extendedPair_incoming]

/-- The unitary from the completed Hilbert tensor product. -/
def extendedTensorator (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    HilbertTensor (𝒵obj X) (𝒵obj Y) ≃ₗᵢ[ℂ] 𝒵obj (X ⊠ Y) :=
  (extendedPair symmetricLaws sectors tensorators X Y).toUnitary

theorem extendedTensorator_pure (x : 𝒵obj X) (y : 𝒵obj Y) :
    extendedTensorator symmetricLaws sectors tensorators X Y (HilbertTensor.pure x y) =
      (extendedPair symmetricLaws sectors tensorators X Y).pure x y :=
  HilbertPair.toUnitary_pure (extendedPair symmetricLaws sectors tensorators X Y) x y

end Wormholes.TracePairingData.CBU

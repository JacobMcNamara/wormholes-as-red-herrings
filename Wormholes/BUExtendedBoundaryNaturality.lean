module

public import Wormholes.BUExtendedBoundaryPair

/-!
# Naturality of the tensor comparison for the full subcategory of boundaries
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
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap extendedBoundary
  embeddingTensor tensor tensorMap

attribute [local irreducible] boundaryPair boundaryOutput

theorem boundaryPair_natural (f : d[A] ⟶ d[B]) (g : d[C] ⟶ d[V])
    (x : 𝒵obj (embedding.{w}.obj d[A])) (y : 𝒵obj (embedding.{w}.obj d[C])) :
    𝒵map (embedding.map f ⊠ₘ embedding.map g) ((boundaryPair symmetricLaws sectors tensorators A C).pure x y) =
    (boundaryPair symmetricLaws sectors tensorators B V).pure (𝒵map (embedding.map f) x)
      (𝒵map (embedding.map g) y) := by
  refine (congrArg (𝒵map (embedding.map f ⊠ₘ embedding.map g))
    (boundaryPair_pure symmetricLaws sectors tensorators A C x y)).trans ?_
  refine (boundaryOutput_natural symmetricLaws sectors (A := A) (B := B) (C := C) (V := V) f g
    ((symmetricLaws.fiberHilbertPair sectors tensorators A C).pure (boundaryEquiv A x)
      (boundaryEquiv C y))).trans ?_
  refine Eq.trans ?_ (boundaryPair_pure symmetricLaws sectors tensorators B V (𝒵map (embedding.map f) x)
    (𝒵map (embedding.map g) y)).symm
  apply congrArg (boundaryOutput symmetricLaws sectors B V)
  refine (symmetricLaws.fiberHilbertPair_natural sectors tensorators (A := A) (B := B) (C := C)
    (E := V) f g (boundaryEquiv A x) (boundaryEquiv C y)).trans ?_
  exact congrArg₂ (fun u v => (symmetricLaws.fiberHilbertPair sectors tensorators B V).pure u v)
    (extendedBoundary_natural sectors cylinders (A := A) (B := B) f x).symm
    (extendedBoundary_natural sectors cylinders (A := C) (B := V) g y).symm

end Wormholes.TracePairingData.CBU

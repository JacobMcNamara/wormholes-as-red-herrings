module

public import Wormholes.BUExtendedBoundary
public import Wormholes.BUExtendedUnitary
public import Wormholes.BUFiberEntityPair
public import Wormholes.BUHilbertPairTransport
public import Wormholes.BUTensorEmbedding

/-!
# The tensor product map on 𝒵(ιA) and 𝒵(ιB)

Transport the tensor product map on (9.10) using the unitary
ιA ⊔ ιB ≅ ι(A ⊔ B). We prove naturality for the double commutant.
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

attribute [local irreducible] CBU.instCategory embedding extendedMap extendedBoundary
  embeddingTensor tensor tensorMap

theorem extendedBoundary_inv_map (f : d[A] ⟶ d[B]) (z : sectors.extendedHilbert cylinders A) :
    𝒵map (embedding.{w}.map f) ((boundaryEquiv A).symm z) =
      (boundaryEquiv B).symm (sectors.fiberMap cylinders (A := A) (B := B) f.val f.property z) := by
  apply (boundaryEquiv B).injective
  rw [extendedBoundary_natural, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

def boundaryOutput (A B : Obj) : sectors.extendedHilbert cylinders (disjointUnion.obj A B) ≃ₗᵢ[ℂ]
    𝒵obj (embedding.{w}.obj d[A] ⊠ embedding.obj d[B]) :=
  (extendedBoundary.{w} sectors cylinders (disjointUnion.obj A B)).symm.trans
    (extendedUnitary sectors cylinders (embeddingTensor symmetricLaws d[A] d[B])
      (embeddingTensor_unitary symmetricLaws d[A] d[B])).symm

theorem boundaryOutput_apply (A B : Obj) (z : sectors.extendedHilbert cylinders (disjointUnion.obj A B)) :
    boundaryOutput.{w} symmetricLaws sectors A B z =
      𝒵map (embeddingTensor symmetricLaws d[A] d[B]).inv ((boundaryEquiv (disjointUnion.obj A B)).symm z) := rfl

theorem boundaryOutput_natural (f : d[A] ⟶ d[B]) (g : d[C] ⟶ d[V])
    (z : sectors.extendedHilbert cylinders (disjointUnion.obj A C)) :
    𝒵map (embedding.{w}.map f ⊠ₘ embedding.map g) (boundaryOutput symmetricLaws sectors A C z) =
    boundaryOutput symmetricLaws sectors B V
      (sectors.fiberMap cylinders (A := disjointUnion.obj A C) (B := disjointUnion.obj B V)
        (f ⊠ᵈ g).val (f ⊠ᵈ g).property z) := by
  rw [boundaryOutput_apply, boundaryOutput_apply]
  exact (extendedMap_iso_inv sectors cylinders (embeddingTensor symmetricLaws d[B] d[V])
    (embeddingTensor symmetricLaws d[A] d[C])
    _ _ (embeddingTensor_natural symmetricLaws f g) ((boundaryEquiv (disjointUnion.obj A C)).symm z)).trans
      (congrArg (𝒵map (embeddingTensor symmetricLaws d[B] d[V]).inv)
        (extendedBoundary_inv_map sectors (A := disjointUnion.obj A C) (B := disjointUnion.obj B V) (f ⊠ᵈ g) z))


/-- The tensor comparison on embedded boundaries, prior to imposing the
simultaneous unit, associativity and exchange conditions on the parameters. -/
def boundaryPair (A B : Obj) :
    HilbertPair (𝒵obj (embedding.{w}.obj d[A])) (𝒵obj (embedding.{w}.obj d[B]))
      (𝒵obj (embedding.{w}.obj d[A] ⊠ embedding.obj d[B])) :=
  (symmetricLaws.fiberHilbertPair sectors tensorators A B).transport (boundaryEquiv A) (boundaryEquiv B)
    (boundaryOutput symmetricLaws sectors A B)

theorem boundaryPair_pure (A B : Obj) (x : 𝒵obj (embedding.{w}.obj d[A]))
    (y : 𝒵obj (embedding.{w}.obj d[B])) :
    (boundaryPair symmetricLaws sectors tensorators A B).pure x y =
      boundaryOutput symmetricLaws sectors A B ((symmetricLaws.fiberHilbertPair sectors tensorators A B).pure
        (boundaryEquiv A x) (boundaryEquiv B y)) := rfl

end Wormholes.TracePairingData.CBU

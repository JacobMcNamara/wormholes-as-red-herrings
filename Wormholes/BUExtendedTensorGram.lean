module

public import Wormholes.BUExtendedBoundaryNaturality
public import Wormholes.BUExtendedIncoming

/-!
# Gram kernel of incoming tensor generators

The two cross terms are arrows between embedded objects. Fullness gives
double-commutant arrows and naturality of the boundary product computes
the inner product, without requiring orthogonal or isometric generators.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 260000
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

private theorem lift_along_eq₂ {L M : Type*} (P : L → M → Prop) {l l' : L} {m m' : M}
    (hl : l = l') (hm : m = m') (h : P l m) : P l' m' := by
  rw [← hl, ← hm]
  exact h

theorem boundaryPair_all (f : embedding.{w}.obj d[A] ⟶ embedding.obj d[B])
    (g : embedding.{w}.obj d[C] ⟶ embedding.obj d[V])
    (x : 𝒵obj (embedding.{w}.obj d[A])) (y : 𝒵obj (embedding.{w}.obj d[C])) :
    𝒵map (f ⊠ₘ g) ((boundaryPair symmetricLaws sectors tensorators A C).pure x y) =
    (boundaryPair symmetricLaws sectors tensorators B V).pure (𝒵map f x) (𝒵map g y) := by
  exact lift_along_eq₂ (fun (u : embedding.{w}.obj d[A] ⟶ embedding.obj d[B])
      (v : embedding.{w}.obj d[C] ⟶ embedding.obj d[V]) =>
    𝒵map (u ⊠ₘ v) ((boundaryPair symmetricLaws sectors tensorators A C).pure x y) =
      (boundaryPair symmetricLaws sectors tensorators B V).pure (𝒵map u x) (𝒵map v y))
    (embedding.{w}.map_preimage (X := d[A]) (Y := d[B]) f)
    (embedding.{w}.map_preimage (X := d[C]) (Y := d[V]) g)
    (boundaryPair_natural symmetricLaws sectors tensorators (A := A) (B := B) (C := C) (V := V)
      (embedding.{w}.preimage f) (embedding.{w}.preimage g) x y)

def incomingTensor (X Y : CBU.{w} bordisms partitionFunction traceFolds) (a : Incoming sectors cylinders X)
    (b : Incoming sectors cylinders Y) :
    𝒵obj (X ⊠ Y) :=
  𝒵map (a.hom ⊠ₘ b.hom) ((boundaryPair symmetricLaws sectors tensorators a.manifold b.manifold).pure a.vec b.vec)

theorem incomingTensor_gram (X Y : CBU.{w} bordisms partitionFunction traceFolds)
    (a a' : Incoming sectors cylinders X) (b b' : Incoming sectors cylinders Y) :
    inner ℂ (incomingTensor symmetricLaws sectors tensorators X Y a b)
      (incomingTensor symmetricLaws sectors tensorators X Y a' b') =
      inner ℂ (incomingVector sectors cylinders X a) (incomingVector sectors cylinders X a') *
        inner ℂ (incomingVector sectors cylinders Y b) (incomingVector sectors cylinders Y b') := by
  unfold incomingTensor incomingVector
  rw [extendedMap_inner, ← tensorMap_dagger, ← tensorMap_comp, boundaryPair_all,
    HilbertPair.pure_inner, extendedMap_inner sectors cylinders a.hom, extendedMap_inner sectors cylinders b.hom]

theorem incomingTensor_post (f : X ⟶ X') (g : Y ⟶ Y')
    (a : Incoming sectors cylinders X) (b : Incoming sectors cylinders Y) :
    incomingTensor symmetricLaws sectors tensorators X' Y' (incomingPost sectors cylinders f a)
      (incomingPost sectors cylinders g b) =
      𝒵map (f ⊠ₘ g) (incomingTensor symmetricLaws sectors tensorators X Y a b) := by
  change 𝒵map ((a.hom ≫ f) ⊠ₘ (b.hom ≫ g)) ((boundaryPair symmetricLaws sectors tensorators a.manifold
    b.manifold).pure a.vec b.vec) = _
  rw [tensorMap_comp, extendedMap_comp]
  rfl

end Wormholes.TracePairingData.CBU

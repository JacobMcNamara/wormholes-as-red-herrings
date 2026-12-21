module

public import Wormholes.TannakaAction

/-!
# The action of every symmetry on the tensor product is diagonal
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData

open scoped CBU CBUvN

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000


namespace CBU.FiberRestriction

variable {sectors : SectorRepresentatives bordisms partitionFunction
  symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {tensorators : symmetricLaws.TensoratorMatrices sectors} (e : FiberRestriction.{h} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (J : (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension)
  {X Y V : CBU.{h} bordisms partitionFunction symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {A B : Obj}

local notation "traceFolds" => symmetricLaws.toGluingIdentities.presentation.traceFolds
set_option quotPrecheck false in
local notation "L₀" => (𝒵.analyticModel symmetricLaws boundaryGeometry).presentation
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local infixr:70 " ⊠ " => CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap extendedPair extendedGrade comparison

local notation "Γ" => QFTWithCylinderIdentities.Aut (Realization.toQFTWithCylinderIdentities
  (𝒵.analyticModel symmetricLaws boundaryGeometry))
local notation "ρ" => e.action J
attribute [local irreducible] action


theorem action_pair_on_embeddings (g : Γ) (x : 𝒵obj ι[A]) (y : 𝒵obj ι[B]) :
    ρ (ι[A] ⊠ ι[B]) g ((π₀ ι[A] ι[B]).pure x y) =
      (π₀ ι[A] ι[B]).pure (ρ ι[A] g x) (ρ ι[B] g y) := by
  apply extendedMap_iso_injective sectors (cylinders := cylinders) (embeddingTensor symmetricLaws d[A] d[B])
  apply (e.val (disjointUnion.obj A B)).injective
  let f := (embeddingTensor symmetricLaws d[A] d[B]).hom
  have h₁ := e.action_natural J f g ((π₀ ι[A] ι[B]).pure x y)
  have h₂ := e.action_on_embedding J (A := disjointUnion.obj A B) g (𝒵map f ((π₀ ι[A] ι[B]).pure x y))
  have h₃ := congrArg (𝒵.action (disjointUnion.obj A B) g) (e.tensor A B x y)
  have h₄ := 𝒵.evolution.symmetry_preserves_tensor 𝒵.gradedFactorization.constraints g (A,B)
    (e.val A x) (e.val B y)
  have h₅ := congrArg₂ (fun a b => 𝒵.tensor A B (HilbertTensor.pure a b))
    (e.action_on_embedding J (A := A) g x).symm (e.action_on_embedding J (A := B) g y).symm
  have h₆ := e.tensor A B (ρ ι[A] g x) (ρ ι[B] g y)
  exact (congrArg (e.val _) h₁.symm).trans
    (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆.symm))))

attribute [local semireducible] extendedPair

/-- Diagonal action on the completed graded Hilbert tensor, including
arbitrary support projections and any allowed family of summands. -/
theorem action_pair (g : Γ) (x : 𝒵obj X) (y : 𝒵obj Y) :
    ρ (X ⊠ Y) g ((π₀ X Y).pure x y) =
      (π₀ X Y).pure (ρ X g x) (ρ Y g y) := by
  refine HilbertPair.ofGram_ext
    (incomingVector sectors cylinders X) (incomingVector sectors cylinders Y)
      (incomingTensor symmetricLaws sectors tensorators X Y)
    (incomingVector_dense sectors cylinders X) (incomingVector_dense sectors cylinders Y)
    (incomingTensor_gram symmetricLaws sectors tensorators X Y) (incomingTensor_total symmetricLaws sectors
      tensorators X Y)
    (π₀ X Y) (ρ X g).toLinearIsometry.toContinuousLinearMap
    (ρ Y g).toLinearIsometry.toContinuousLinearMap
    (ρ (X ⊠ Y) g).toLinearIsometry.toContinuousLinearMap ?_ x y
  intro a b
  change ρ (X ⊠ Y) g (incomingTensor symmetricLaws sectors tensorators X Y a b) =
    (π₀ X Y).pure (ρ X g (incomingVector sectors cylinders X a)) (ρ Y g (incomingVector sectors cylinders Y b))
  rw [← extendedPair_incoming]
  unfold incomingVector
  have h := extendedPair_natural symmetricLaws sectors tensorators a.hom b.hom a.vec b.vec
  refine (congrArg (ρ (X ⊠ Y) g) h.symm).trans ?_
  refine (e.action_natural J (a.hom ⊠ₘ b.hom) g _).trans ?_
  refine (congrArg (𝒵map (a.hom ⊠ₘ b.hom))
    (e.action_pair_on_embeddings J (A := a.manifold) (B := b.manifold) g a.vec b.vec)).trans ?_
  refine (extendedPair_natural symmetricLaws sectors tensorators a.hom b.hom
    (ρ ι[a.manifold] g a.vec) (ρ ι[b.manifold] g b.vec)).trans ?_
  exact congrArg₂ (fun x y => (π₀ X Y).pure x y)
    (e.action_natural J a.hom g a.vec).symm (e.action_natural J b.hom g b.vec).symm

end CBU.FiberRestriction
end Wormholes.TracePairingData

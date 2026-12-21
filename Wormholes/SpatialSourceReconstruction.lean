module

public import Wormholes.SpatialSourceInterior

/-!
# Reconstruction using the Pin⁺ identity for the ket of N̄†

The relation between the ket of N̄† and the ket of N follows from
the Hermitian structure and the twist. It therefore need not be
supplied separately in this reconstruction theorem.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open Filter
open scoped Topology

open CategoryTheory TracePairingData
open Wormholes.Spatial

universe w u v c r a

variable {Component : Type u} [Groupoid.{v} Component]
  {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,r} Closed (Boundary.{w} Component)} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Bordisms.Conjugation cylinders}
  {hermitianData : HermitianData Component} {he : bordisms.empty = empty Component} {hs : bordisms.disj = sum}
  {post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z}
  (hermitianLaws : hermitianData.HermitianLaws) (e : bordisms.bar = (map hermitianData.bar).obj)

local notation "boundaryOps" => hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht conjugation

variable (partialDuality : hermitianData.PartialDuality he hs post (hermitianData.doubleRho e
  hermitianLaws.comm) ht conjugation)
  (boundaryGeometry : (hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht conjugation).BoundaryGeometry.{a})
    (compatibility : Compatible partialDuality e boundaryGeometry)

variable (conjugationAndKetLaws : ConjugationAndKetLaws hermitianLaws e boundaryGeometry) (closure : (hermitianData.ops he hs post
  (hermitianData.doubleRho e hermitianLaws.comm) ht conjugation).Supertrace)
  (cross : closure.CrossJoining) (cylinderContractions : Bordisms.CylinderContractions boundaryGeometry)

local notation "diagramsForBordisms" => Bordisms.BordismIdentities.diagrams
  (bordismIdentities hermitianLaws e partialDuality boundaryGeometry compatibility conjugationAndKetLaws closure cross cylinderContractions)

universe h h' n

variable (partitionFunction : PartitionFunction bordisms.reflection)

include partialDuality compatibility conjugationAndKetLaws closure cross cylinderContractions in
theorem existence :
    ∃ (𝒵₁ : FunctorialQFT.{max (w+1) u r} (boundaryOps) partitionFunction)
      (𝒯 : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (bordisms.bar A)),
      (∀ {A D} (f : bordisms.Hom A D) (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.evolution.op (conjugation.conj f)
        (𝒯 A x) = 𝒯 D (𝒵₁.evolution.op f x)) ∧
      (∀ A (x : 𝒵₁.evolution.stateSpace A), HEq (𝒯 (bordisms.bar A) (𝒯 A x)) x) ∧
      ∀ A (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (twist hermitianData.twistIso A) x =
        (𝒵₁.grade A).parity x := by
  obtain ⟨𝒵₁⟩ := (diagramsForBordisms).existence partitionFunction
  exact ⟨𝒵₁, (diagramsForBordisms).𝒯 𝒵₁, (diagramsForBordisms).𝒯_natural 𝒵₁,
    fun A => 𝒯_square_eq_id partialDuality e boundaryGeometry compatibility A (diagramsForBordisms) 𝒵₁,
    𝒵₁.spin_statistics (diagramsForBordisms).laws.toGluingIdentities boundaryGeometry.twistLaws⟩

variable {partitionFunction} (𝒵₁ : FunctorialQFT.{h} (hermitianData.ops he hs post (hermitianData.doubleRho
  e hermitianLaws.comm) ht conjugation) partitionFunction)
  (𝒵₂ : FunctorialQFT.{h'} (hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht
    conjugation) partitionFunction)

include partialDuality compatibility conjugationAndKetLaws closure cross cylinderContractions

theorem uniqueness :
    ∃ q : 𝒵₁.Iso 𝒵₂, ∀ A (x : 𝒵₁.evolution.stateSpace A),
      q.val (bordisms.bar A) ((diagramsForBordisms).𝒯 𝒵₁ A x) = (diagramsForBordisms).𝒯 𝒵₂ A (q.val A x) := by
  obtain ⟨q⟩ := (diagramsForBordisms).uniqueness 𝒵₁ 𝒵₂
  exact ⟨q, (diagramsForBordisms).iso_𝒯 𝒵₁ 𝒵₂ q⟩

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  (diagramsForBordisms).invariance 𝒵₁

/-- 𝒯̂_{Ā} 𝒯̂_A is the identity. Composing with the inverse of the
map induced by (ρ_{Ā}^∨)⁻¹ ∘ ρ_A gives fermion parity. -/
theorem 𝒯_square_and_parity (A : Boundary.{w} Component) (x : 𝒵₁.evolution.stateSpace A) :
    HEq ((diagramsForBordisms).𝒯 𝒵₁ (bordisms.bar A) ((diagramsForBordisms).𝒯 𝒵₁ A x)) x ∧
    (𝒵₁.map (hermitianData.twistAt e A)).symm ((diagramsForBordisms).𝒯 𝒵₁ (bordisms.bar A) ((diagramsForBordisms).𝒯 𝒵₁ A x)) =
      (𝒵₁.grade A).parity x :=
  ⟨𝒯_square_eq_id partialDuality e boundaryGeometry compatibility A (diagramsForBordisms) 𝒵₁ x, (hermitianStructure partialDuality e boundaryGeometry compatibility).𝒯_square_after_inverseDualCompRho (diagramsForBordisms) 𝒵₁ A x⟩

open TracePairingData.CBU

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (tensorators : (Bordisms.BordismIdentities.diagrams (bordismIdentities hermitianLaws e partialDuality boundaryGeometry compatibility conjugationAndKetLaws closure
    cross cylinderContractions)).laws.TensoratorMatrices sectors)
  (hTensorators : tensorators ∈ (Bordisms.BordismIdentities.diagrams (bordismIdentities hermitianLaws e partialDuality boundaryGeometry compatibility conjugationAndKetLaws
    closure cross cylinderContractions)).laws.coherentTensorators sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 (Bordisms.Diagrams.laws (diagramsForBordisms)) boundaryGeometry sectors tensorators hTensorators

/-- 𝒯̂_{Ā} 𝒯̂_A = id on the Hilbert space constructed in (9.10). -/
theorem reconstructed𝒯_square_eq_id (A : Boundary.{w} Component) :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{n}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x :=
  extended𝒯_square_eq_id partialDuality e boundaryGeometry compatibility A (diagramsForBordisms) sectors tensorators hTensorators

end Wormholes.Spatial.Boundary.HermitianData

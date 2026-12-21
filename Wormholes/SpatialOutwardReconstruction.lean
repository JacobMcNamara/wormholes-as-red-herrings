module

public import Wormholes.SpatialOutwardGeometry
public import Wormholes.SpatialSourceReconstruction
public import Wormholes.TFDTheory

/-!
# Reconstruction for bordisms presented by their outgoing boundary

Apply the categorical reconstruction theorem using disjoint union,
gluing, Hermitian structures and positive cylinders on these classes.
This is an intermediate implication. The proof for 𝓧-manifolds
constructs the bordisms and verifies the geometric hypotheses.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
local notation "emptyBoundary" => Boundary.empty Component
local notation "θ" => Boundary.twist hermitianData.twistIso

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

local notation "boundaryOperations" => gluing.ops K ht hc
variable (h : gluing.Coherent) (cylinderContractions : Bordisms.CylinderContractions (gluing.geometry K ht hc h))

local notation "geometryOfBoundaries" => gluing.geometry K ht hc h
local notation "bordismDiagrams" => Bordisms.BordismIdentities.diagrams (gluing.bordismIdentities K ht hc h
  cylinderContractions)

universe y z n

variable (partitionFunction : PartitionFunction gluing.bordisms.reflection)

include h cylinderContractions

theorem existence :
    ∃ (𝒵₁ : FunctorialQFT.{max (w+1) u v i} (boundaryOperations) partitionFunction)
      (𝒯 : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (conjugateBoundary A)),
      (∀ {A B} (x : BordismIsoClass boundaryFunctor hermitianData A B) (a : 𝒵₁.evolution.stateSpace A),
        𝒵₁.evolution.op (bar hermitianData hermitianLaws regionConjugation x) (𝒯 A a) =
          𝒯 B (𝒵₁.evolution.op x a)) ∧
      (∀ A (a : 𝒵₁.evolution.stateSpace A), HEq (𝒯 (conjugateBoundary A) (𝒯 A a)) a) ∧
      ∀ A (a : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (θ A) a = (𝒵₁.grade A).parity a :=
  Boundary.HermitianData.existence hermitianLaws rfl (gluing.partialDuality K ht hc) (geometryOfBoundaries)
    (gluing.compatible K ht hc h)
    (gluing.conjugationAndKetLaws K ht hc h) (gluing.closure K ht hc)
      (gluing.cross_joining K ht hc) cylinderContractions partitionFunction

variable {partitionFunction} (𝒵₁ : FunctorialQFT.{y} (gluing.ops K ht hc) partitionFunction)
  (𝒵₂ : FunctorialQFT.{z} (gluing.ops K ht hc) partitionFunction)

theorem uniqueness :
    ∃ p : 𝒵₁.Iso 𝒵₂, ∀ A (a : 𝒵₁.evolution.stateSpace A),
      p.val (conjugateBoundary A) ((bordismDiagrams).𝒯 𝒵₁ A a) = (bordismDiagrams).𝒯 𝒵₂ A (p.val A a) := by
  obtain ⟨p⟩ := (bordismDiagrams).uniqueness 𝒵₁ 𝒵₂
  exact ⟨p, (bordismDiagrams).iso_𝒯 𝒵₁ 𝒵₂ p⟩

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : BordismIsoClass boundaryFunctor hermitianData
        (emptyBoundary) A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  (bordismDiagrams).invariance 𝒵₁

theorem canonical_square (A : Boundary.{w} Component) (a : 𝒵₁.evolution.stateSpace A) :
    HEq ((bordismDiagrams).𝒯 𝒵₁ (conjugateBoundary A) ((bordismDiagrams).𝒯 𝒵₁ A a)) a :=
  Boundary.HermitianData.𝒯_square_eq_id (gluing.partialDuality K ht hc) rfl (geometryOfBoundaries)
    (gluing.compatible K ht hc h) A (bordismDiagrams) 𝒵₁ a

theorem tfd_square (A : Boundary.{w} Component) (J₁ : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace
    (conjugateBoundary A))
    (J₂ : 𝒵₁.evolution.stateSpace (conjugateBoundary A) ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (conjugateBoundary
      (conjugateBoundary A)))
    (h₁ : ∀ s > 0, ∀ x y, inner ℂ (𝒵₁.pure A (conjugateBoundary A) y (J₁ x))
      (𝒵₁.evolution.op (ketBordism hermitianData A A (K.cyl A s)) 𝒵₁.evolution.one) =
        inner ℂ y (𝒵₁.evolution.op (K.cyl A s) x))
    (h₂ : ∀ s > 0, ∀ x y, inner ℂ (𝒵₁.pure (conjugateBoundary A) (conjugateBoundary (conjugateBoundary A)) y
      (J₂ x))
      (𝒵₁.evolution.op (ketBordism hermitianData (conjugateBoundary A) (conjugateBoundary A)
        (K.cyl (conjugateBoundary A) s)) 𝒵₁.evolution.one) =
        inner ℂ y (𝒵₁.evolution.op (K.cyl (conjugateBoundary A) s) x)) (a : 𝒵₁.evolution.stateSpace A) :
    HEq (J₂ (J₁ a)) a := by
  have hJ₁ : J₁ = (bordismDiagrams).𝒯 𝒵₁ A :=
    𝒵₁.tfd_unique (bordismDiagrams).laws.toGluingIdentities (geometryOfBoundaries).twistLaws A J₁ h₁
  have hJ₂ : J₂ = (bordismDiagrams).𝒯 𝒵₁ (conjugateBoundary A) :=
    𝒵₁.tfd_unique (bordismDiagrams).laws.toGluingIdentities (geometryOfBoundaries).twistLaws (conjugateBoundary A) J₂ h₂
  rw [hJ₁, hJ₂]
  exact gluing.canonical_square K ht hc h cylinderContractions 𝒵₁ A a

end BordismGluing

end Wormholes.Spatial.Germ.Outward

module

public import Wormholes.UnitaryBordismCollars
public import Wormholes.SpatialOutwardReconstruction
public import Wormholes.TFDTheoryUnique

/-!
# Theorem 1.1 for a unitary bordism category with cylinders

The objects are finite disjoint unions of connected spatial manifolds.
A closed bordism is an endomorphism of ∅. The Hilbert tensor product
is completed. Spin–statistics and the antiunitary 𝒯̂_B of (4.11) are
derived for each unitary functorial QFT.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders.diagrams ht

abbrev Theory := FunctorialQFT.{y} (cylinders.ops ht) partitionFunction

variable {cylinders ht partitionFunction}

/-- The antiunitary 𝒯̂_B : ℋ̃_B ⟶ ℋ̃_{B̄} of (4.11). The expansion
(5.13) of the thermofield double state at any one β > 0 determines it. -/
def 𝒯 (𝒵₁ : cylinders.Theory.{y} ht partitionFunction) (A : Boundary.{w} Component) :
    𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (conjugateBoundary A) := (bordismIdentities).𝒯 𝒵₁ A

/-- Naturality, 𝒯̂_{Ā} 𝒯̂_A = 1, spin–statistics and (5.13).
In `square` the types of the two vectors differ by Ā̄ = A.
`HEq` expresses equality under that identification. -/
structure Canonical (𝒵₁ : cylinders.Theory.{y} ht partitionFunction) : Prop where
  natural : ∀ {A B} (f : BordismIsoClass boundaryFunctor hermitianData A B) (x : 𝒵₁.evolution.stateSpace A),
    𝒵₁.evolution.op (bar hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation f)
      (𝒯 𝒵₁ A x) = 𝒯 𝒵₁ B (𝒵₁.evolution.op f x)
  square : ∀ A (x : 𝒵₁.evolution.stateSpace A), HEq (𝒯 𝒵₁ (conjugateBoundary A) (𝒯 𝒵₁ A x)) x
  spin_statistics : ∀ A (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (θ A) x = (𝒵₁.grade A).parity x
  /-- Choose a common energy eigenbasis |n⟩. At any inverse
  temperature β > 0 the expansion

    |C_A(β/2)⟩ = ∑ₙ exp(−β Eₙ/2) |n⟩ ⊗ T|n⟩

  holds for an antiunitary T exactly when T = 𝒯̂_A. This is (5.13)
  with |n̄⟩ = 𝒯̂_A|n⟩. `HasSum` expresses Hilbert space convergence. -/
  tfd : ∀ A, ∃ (I : Set (𝒵₁.evolution.stateSpace A)) (e : HilbertBasis I ℂ (𝒵₁.evolution.stateSpace A))
    (energy : I → ℝ),
    (∀ i r, 0 < r → 𝒵₁.evolution.op (cylinders.cyl A r) (e i) = (Real.exp (-r * energy i) : ℂ) • e i) ∧
    ∀ β : ℝ, 0 < β → ∀ T : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (conjugateBoundary A),
      HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
        𝒵₁.pure A (conjugateBoundary A) (e i) (T (e i)))
        (𝒵₁.evolution.op (ketBordism hermitianData A A (cylinders.cyl A (β / 2))) 𝒵₁.evolution.one) ↔ T = 𝒯 𝒵₁ A

theorem canonical (𝒵₁ : cylinders.Theory.{y} ht partitionFunction) : Canonical 𝒵₁ where
  natural := (bordismIdentities).𝒯_natural 𝒵₁
  square := unitaryBordisms.bordismGluing.canonical_square cylinders.toCylinders ht cylinders.stable
    unitaryBordisms.coherent (cylinders.cylinderContractions ht) 𝒵₁
  spin_statistics := 𝒵₁.spin_statistics (bordismIdentities).laws.toGluingIdentities (cylinders.geometry
    ht).twistLaws
  tfd := 𝒵₁.tfd_at (bordismIdentities).laws.toGluingIdentities (cylinders.geometry ht).twistLaws

variable (cylinders ht partitionFunction)

/-- The three conclusions with independently chosen Hilbert universes
for the comparison and with no connectedness restriction on A. -/
structure Reconstruction : Prop where
  existence : ∃ 𝒵₁ : cylinders.Theory.{max (w+1) u v i} ht partitionFunction, Canonical 𝒵₁ ∧
    ∀ M : unitaryBordisms.Closed, 𝒵₁.evolution.emptyUnitary (𝒵₁.evolution.op (unitaryBordisms.asArrow M)
      𝒵₁.evolution.one) = partitionFunction.ζ M
  uniqueness : ∀ (𝒵₁ : cylinders.Theory.{y} ht partitionFunction)
    (𝒵₂ : cylinders.Theory.{z} ht partitionFunction),
    ∃ e : 𝒵₁.Iso 𝒵₂, ∀ A (x : 𝒵₁.evolution.stateSpace A),
      e.val (conjugateBoundary A) (𝒯 𝒵₁ A x) = 𝒯 𝒵₂ A (e.val A x)
  invariance : ∀ 𝒵₁ : cylinders.Theory.{y} ht partitionFunction,
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : BordismIsoClass boundaryFunctor hermitianData
        (emptyBoundary) A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A)

/-- Combine (a), (b) and (c). Only the first line uses Q, the QFT
already constructed for (a). The proofs of (b) and (c) apply to
arbitrary QFTs with partition function ζ. For the construction
of Q from the fiber functor see `via_baby_universe`. -/
theorem ofTheory (𝒵₁ : cylinders.Theory.{max (w+1) u v i} ht partitionFunction) :
    cylinders.Reconstruction.{y,z} ht partitionFunction where
  existence := ⟨𝒵₁,canonical 𝒵₁,Bordisms.Diagrams.closed_value 𝒵₁⟩
  uniqueness := unitaryBordisms.bordismGluing.uniqueness cylinders.toCylinders ht cylinders.stable
    unitaryBordisms.coherent (cylinders.cylinderContractions ht)
  invariance := (bordismIdentities).invariance

/-- Reconstruction from a categorical unitary structure, a cuttable
positive translation family, thermal continuity and the scalar axioms. -/
theorem reconstruction : cylinders.Reconstruction.{y,z} ht partitionFunction := by
  obtain ⟨Q⟩ := (bordismIdentities).existence partitionFunction
  exact cylinders.ofTheory ht partitionFunction Q

end Cylinders

end UnitaryBordism
end Wormholes

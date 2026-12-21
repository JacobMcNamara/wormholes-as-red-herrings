module

public import Wormholes.PinCShortCylinderContraction
public import Wormholes.SpatialOutwardReconstruction
public import Wormholes.TFDTheoryUnique

/-!
# Conditional reconstruction for Pinᶜ collars

The same 𝒯̂ occurs in covariance, the identity 𝒯̂² = 1 and the
thermofield double at each β > 0. In addition to the gluing data
we assume the short cylinder test for each boundary consisting
of a single collar with reflections.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

open TracePairingData Wormholes.Spatial
open Wormholes.Spatial.Germ.Outward

universe w c k s y z

variable {d : Axis L} {RegionIndex : Type k} [Groupoid.{s} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)}
  {regionConjugation : RegionConjugation boundaryFunctor (Boundary.map (bar d))}
    {W : Outward.Union boundaryFunctor}
  {Closed : Type c} [Star Closed] [CommMonoid Closed]
  (gluing : BordismGluing (boundaryData d) (hermitianLaws d) regionConjugation W Closed)
    (K : gluing.bordisms.Cylinders)

variable [TopologicalSpace Closed] (ht : K.Thermal) (hc : gluing.Stable K)
  (h : gluing.Coherent) (t : CoverPieces gluing K) (partitionFunction :
    PartitionFunction gluing.bordisms.reflection)

local notation "𝔟" => Functor.obj (Boundary.map (bar d))
local notation "𝕊" => gluing.ops K ht hc
local notation "𝔼" => gluing.geometry K ht hc h
local notation "𝕋" => Iff.mp (cover_iff_tests gluing K ht hc h) t
local notation "𝕐" => Bordisms.BordismIdentities.diagrams (gluing.bordismIdentities K ht hc h (𝕋))

set_option maxHeartbeats 700000 in
theorem outward_reconstruction :
    ∃ (𝒵₁ : FunctorialQFT.{max (w+1) (a+1) (j+1) l (m+1) r (u+1) (v+1) k} (𝕊) partitionFunction)
      (𝒯 : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (𝔟 A)),
      (∀ x : Closed, 𝒵₁.evolution.emptyUnitary (𝒵₁.evolution.op (gluing.closed.symm x) 𝒵₁.evolution.one) =
        partitionFunction.ζ x) ∧
      (∀ {A B} (f : BordismIsoClass boundaryFunctor (boundaryData d) A B) (x : 𝒵₁.evolution.stateSpace A),
        𝒵₁.evolution.op (Outward.bar (boundaryData d) (hermitianLaws d) regionConjugation f) (𝒯 A x) =
          𝒯 B (𝒵₁.evolution.op f x)) ∧
      (∀ A (x : 𝒵₁.evolution.stateSpace A), HEq (𝒯 (𝔟 A) (𝒯 A x)) x) ∧
      (∀ A (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (Boundary.twist (twistIso d) A) x = (𝒵₁.grade A).parity x) ∧
      (∀ A, ∃ (I : Set (𝒵₁.evolution.stateSpace A)) (e : HilbertBasis I ℂ (𝒵₁.evolution.stateSpace A))
        (energy : I → ℝ),
        (∀ i r, 0 < r → 𝒵₁.evolution.op (K.cyl A r) (e i) = (Real.exp (-r * energy i) : ℂ) • e i) ∧
        ∀ β : ℝ, 0 < β → ∀ J : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (𝔟 A),
          HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
            𝒵₁.pure A (𝔟 A) (e i) (J (e i)))
            (𝒵₁.evolution.op (ketBordism (boundaryData d) A A (K.cyl A (β / 2))) 𝒵₁.evolution.one) ↔ J = 𝒯 A) ∧
      (∀ 𝒵₂ : FunctorialQFT.{y} (𝕊) partitionFunction, ∃ e : 𝒵₁.Iso 𝒵₂, ∀ A (x : 𝒵₁.evolution.stateSpace A),
        e.val (𝔟 A) (𝒯 A x) = (𝕐).𝒯 𝒵₂ A (e.val A x)) ∧
      CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : BordismIsoClass boundaryFunctor (boundaryData d)
        (Boundary.empty _) A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) := by
  obtain ⟨𝒵₁⟩ := (𝕐).existence partitionFunction
  exact ⟨𝒵₁, (𝕐).𝒯 𝒵₁, Bordisms.Diagrams.closed_value 𝒵₁, (𝕐).𝒯_natural 𝒵₁,
    gluing.canonical_square K ht hc h (𝕋) 𝒵₁,
    𝒵₁.spin_statistics (𝕐).laws.toGluingIdentities (𝔼).twistLaws,
    𝒵₁.tfd_at (𝕐).laws.toGluingIdentities (𝔼).twistLaws,
    fun 𝒵₂ => gluing.uniqueness K ht hc h (𝕋) 𝒵₁ 𝒵₂,
    gluing.invariance K ht hc h (𝕋) 𝒵₁⟩

end Wormholes.PinPlus.PinC.CollarWithReflections

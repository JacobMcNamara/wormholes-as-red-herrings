module

public import Wormholes.PinCOutgoingReconstruction
public import Wormholes.SpatialBordismGluing

/-!
# Reconstruction from geometric pushouts on the coupled labels

The cover comparisons are consequences of gluing. The same QFT
and the same antiunitaries give covariance, the identity 𝒯̂² = 1
and determination by the thermofield double at each β > 0.
Existence of the geometric realization, cylinders, regularity and
the partition function remain hypotheses.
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

universe e h
variable {E : Type e} [Category.{h} E] {F : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ E}
  {regionData : Realization boundaryFunctor F} {forgetArrow : ForgetArrowOfTime (boundaryData d) F}
  (assembly : regionData.Assembly forgetArrow (hermitianLaws d) regionConjugation W)
    (C₀ : assembly.ClosedModel Closed)
  (K : (assembly.bordismGluing C₀).bordisms.Cylinders)

local notation "bordismGluing" => assembly.bordismGluing C₀

theorem cover_of_pushouts (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)) :
    CoverAt (bordismGluing) K A :=
  (cover_iff_at (bordismGluing) K A).mpr fun ε hε =>
    ⟨ε/2,half_pos hε,half_lt_self hε,assembly.six C₀ K A _ (half_pos hε)⟩

theorem pieces_of_pushouts : CoverPieces (bordismGluing) K :=
  fun X => cover_of_pushouts assembly C₀ K (Boundary.singleton X)

variable [TopologicalSpace Closed] (ht : K.Thermal) (hc : (assembly.bordismGluing C₀).Stable K)
  (partitionFunction : PartitionFunction (assembly.bordismGluing C₀).bordisms.reflection)

local notation "𝔟" => Functor.obj (Boundary.map (bar d))
local notation "𝕊" => BordismGluing.ops (bordismGluing) K ht hc
local notation "𝕐" => Bordisms.BordismIdentities.diagrams
  (BordismGluing.bordismIdentities (bordismGluing) K ht hc (assembly.coherent C₀) (assembly.cylinderContractions C₀ K ht hc))

set_option maxHeartbeats 700000 in
theorem pushout_reconstruction :
    ∃ (𝒵₁ : FunctorialQFT.{max (w+1) (a+1) (j+1) l (m+1) r (u+1) (v+1) k} (𝕊) partitionFunction)
      (𝒯 : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (𝔟 A)),
      (∀ x : Closed, 𝒵₁.evolution.emptyUnitary (𝒵₁.evolution.op ((bordismGluing).closed.symm x) 𝒵₁.evolution.one) =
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
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  outward_reconstruction (bordismGluing) K ht hc (assembly.coherent C₀) (pieces_of_pushouts assembly C₀ K) partitionFunction

end Wormholes.PinPlus.PinC.CollarWithReflections

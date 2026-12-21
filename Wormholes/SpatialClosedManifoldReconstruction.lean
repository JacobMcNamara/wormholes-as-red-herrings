module

public import Wormholes.SpatialCylinderTraces
public import Wormholes.SpatialOutwardReconstruction
public import Wormholes.TFDTheoryUnique

/-!
# Reconstruction from ζ on representatives of closed manifolds

Pass to isomorphism classes, then apply the reconstruction theorem
to this bordism category. Part (c) identifies the image of ℋ_B in
ℋ̃_B, also when B is disconnected.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
variable {unionData : Union boundaryFunctor}
universe l n z
variable {I : Type l} {X₀ : I → Type n} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData}

open GeometricAmplitude

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  [∀ i, TopologicalSpace (X₀ i)]
  {ζ : ∀ i, X₀ i → ℂ}

variable (K : (assembly.bordismGluing C₀).bordisms.Cylinders)

open TracePairingData

universe y y'
variable (hc : (assembly.bordismGluing C₀).Stable K) (T₀ : U₀.CylinderTraceRepresentatives C₀ K)
  (a : U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ)

include a

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1200000 in
theorem reconstruction :
    letI := finalTopology (U₀.value C₀)
    let P := assembly.bordismGluing C₀
    let h := assembly.coherent C₀
    let ht := T₀.thermal
    let O := P.ops K ht hc
    let Y₀ := (P.bordismIdentities K ht hc h (assembly.cylinderContractions C₀ K ht hc)).diagrams
    ∃ partitionFunction : PartitionFunction P.bordisms.reflection,
      (∀ i x, partitionFunction.ζ (U₀.value C₀ i x) = ζ i x) ∧
      (∃ 𝒵₁ : FunctorialQFT.{max (w+1) u v i} O partitionFunction, ∀ i x,
        𝒵₁.evolution.emptyUnitary (𝒵₁.evolution.op (U₀.asClosed i x) 𝒵₁.evolution.one) = ζ i x) ∧
      (∀ (𝒵₁ : FunctorialQFT.{y} O partitionFunction) (𝒵₂ : FunctorialQFT.{y'} O partitionFunction),
        ∃ e : 𝒵₁.Iso 𝒵₂, ∀ A (x : 𝒵₁.evolution.stateSpace A),
          e.val (conjugateBoundary A) (Y₀.𝒯 𝒵₁ A x) = Y₀.𝒯 𝒵₂ A (e.val A x)) ∧
      ∀ 𝒵₁ : FunctorialQFT.{y} O partitionFunction,
        (∀ {A B} (f : BordismIsoClass boundaryFunctor hermitianData A B) (x : 𝒵₁.evolution.stateSpace A),
          𝒵₁.evolution.op (bar hermitianData hermitianLaws regionConjugation f) (Y₀.𝒯 𝒵₁ A x) =
            Y₀.𝒯 𝒵₁ B (𝒵₁.evolution.op f x)) ∧
        (∀ A (x : 𝒵₁.evolution.stateSpace A), HEq (Y₀.𝒯 𝒵₁ (conjugateBoundary A) (Y₀.𝒯 𝒵₁ A x)) x) ∧
        (∀ A (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (θ A) x = (𝒵₁.grade A).parity x) ∧
        (∀ A, ∃ (D₀ : Set (𝒵₁.evolution.stateSpace A)) (e : HilbertBasis D₀ ℂ (𝒵₁.evolution.stateSpace A))
          (energy : D₀ → ℝ),
          (∀ i r, 0 < r → 𝒵₁.evolution.op (K.cyl A r) (e i) = (Real.exp (-r * energy i) : ℂ) • e i) ∧
          ∀ β : ℝ, 0 < β → ∀ T : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (conjugateBoundary A),
            HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
              𝒵₁.pure A (conjugateBoundary A) (e i) (T (e i)))
              (𝒵₁.evolution.op (ketBordism hermitianData A A (K.cyl A (β / 2))) 𝒵₁.evolution.one) ↔ T =
                Y₀.𝒯 𝒵₁ A) ∧
        CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
        ∀ A, (Submodule.span ℂ (Set.range (fun f : BordismIsoClass boundaryFunctor hermitianData
          (emptyBoundary) A =>
          𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) := by
  let _ := finalTopology (U₀.value C₀)
  intro P h ht O Y₀
  obtain ⟨partitionFunction,hZ,_⟩ := a.descend C₀
  obtain ⟨𝒵₁⟩ := Y₀.existence partitionFunction
  have cylinderContractions := assembly.cylinderContractions C₀ K ht hc
  refine ⟨partitionFunction,hZ,⟨𝒵₁,?_⟩,P.uniqueness K ht hc h cylinderContractions,?_⟩
  · intro i x
    have hv := Bordisms.Diagrams.closed_value 𝒵₁ (U₀.value C₀ i x)
    have he : P.closed.symm (U₀.value C₀ i x) = U₀.asClosed i x :=
      C₀.identify.symm_apply_apply _
    erw [he] at hv
    exact hv.trans (hZ i x)
  · intro 𝒵₂
    let Y := P.geometry K ht hc h
    exact ⟨Y₀.𝒯_natural 𝒵₂, P.canonical_square K ht hc h cylinderContractions 𝒵₂,
      𝒵₂.spin_statistics Y₀.laws.toGluingIdentities Y.twistLaws,
      𝒵₂.tfd_at Y₀.laws.toGluingIdentities Y.twistLaws,
      P.invariance K ht hc h cylinderContractions 𝒵₂⟩

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward

module

public import Wormholes.SourceLocalCylinderTraces

/-!
# Reconstruction given continuity of β ↦ S¹_β × B (B.26)

The axioms for ζ on the spaces of 𝓧-structures descend to closed
𝓧-manifolds up to 𝓧-isomorphism. It suffices that tr_Bord(C_B(β))
varies continuously as a class for β > 0. In particular one can use
a different underlying manifold on each open interval, provided the
classes agree on overlaps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedRepresentatives

open CategoryTheory GeometricAmplitude TracePairingData

universe w u v e h i j l n z y y'

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)} {unionData : Union boundaryFunctor}
  {I : Type l} {X₀ : I → Type n} [∀ i, TopologicalSpace (X₀ i)]
  {Closed : Type z} [Star Closed] [CommMonoid Closed] {assembly : regionData.Assembly forgetArrow hermitianLaws
    regionConjugation unionData}
  (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  (K : (assembly.bordismGluing C₀).bordisms.Cylinders) (hc : (assembly.bordismGluing C₀).Stable K)

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1200000 in
/-- The conclusion of `ClosedRepresentatives.reconstruction` assuming
continuity of the class of the ordinary trace of the cylinder.
The same 𝒯̂_B occurs in naturality, 𝒯̂_B̄ 𝒯̂_B = 1, the unitary
equivalence of QFTs and the formula for the thermofield double. -/
def Reconstructed (ht : U₀.ClassThermal C₀ K) (ζ : ∀ i, X₀ i → ℂ) : Prop :=
  letI := finalTopology (U₀.value C₀)
  let P := assembly.bordismGluing C₀
  let h := assembly.coherent C₀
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
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A)

variable {ζ : ∀ i, X₀ i → ℂ}

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1200000 in
/-- Reconstruction uses thermal continuity on classes and the original
scalar hypotheses. -/
theorem reconstruction_of_thermal (ht : U₀.ClassThermal C₀ K) (a : U₀.Axioms regionData forgetArrow
    hermitianLaws regionConjugation unionData ζ) :
    U₀.Reconstructed C₀ K hc ht ζ := by
  let _ := finalTopology (U₀.value C₀)
  unfold Reconstructed
  intro P h O Y₀
  obtain ⟨Z, hZ, _⟩ := a.descend C₀
  obtain ⟨Q⟩ := Y₀.existence Z
  have cylinderContractions := assembly.cylinderContractions C₀ K ht hc
  refine ⟨Z, hZ, ⟨Q, ?_⟩, P.uniqueness K ht hc h cylinderContractions, ?_⟩
  · intro i x
    have he : P.closed.symm (U₀.value C₀ i x) = U₀.asClosed i x :=
      C₀.identify.symm_apply_apply _
    have hv := Bordisms.Diagrams.closed_value Q (U₀.value C₀ i x)
    erw [he] at hv
    exact hv.trans (hZ i x)
  · intro N
    let Y := P.geometry K ht hc h
    exact ⟨Y₀.𝒯_natural N, P.canonical_square K ht hc h cylinderContractions N,
      N.spin_statistics Y₀.laws.toGluingIdentities Y.twistLaws,
      N.tfd_at Y₀.laws.toGluingIdentities Y.twistLaws,
      P.invariance K ht hc h cylinderContractions N⟩

/-- For each B use representatives on one fixed manifold for all β > 0. -/
theorem reconstruction_of_trace_representatives (T : U₀.CylinderTraceRepresentatives C₀ K)
    (a : U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ) :
      U₀.Reconstructed C₀ K hc T.thermal ζ :=
  U₀.reconstruction C₀ K hc T a

/-- It suffices to have such representatives near each β > 0. -/
theorem reconstruction_of_local_trace_representatives (T : U₀.LocalCylinderTraceRepresentatives C₀ K)
    (a : U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ) :
      U₀.Reconstructed C₀ K hc T.thermal ζ :=
  U₀.reconstruction_of_thermal C₀ K hc T.thermal a

end Wormholes.Spatial.Germ.Outward.Realization.ClosedRepresentatives

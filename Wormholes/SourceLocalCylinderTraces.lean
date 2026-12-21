module

public import Wormholes.SpatialClosedManifoldReconstruction

/-!
# Local representatives of tr_Bord C_B(β) for β > 0

Continuity of the class of the closed 𝓧-manifold can be checked
by continuous lifts near each positive β. The fixed manifold
chosen for a lift may depend on the neighborhood. Only its class
has to agree on overlaps. The ordinary trace includes θ_B.
-/

@[expose] public noncomputable section

namespace Wormholes

open Filter Set
open scoped Topology

namespace GeometricAmplitude

/-- Continuity of a class-valued family follows from local lifts to the
spaces of 𝓧-structures. Each representative only needs to be continuous at the
point where it is used. -/
theorem continuousOn_of_local_sources {I Closed A : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace A]
    (classOf : ∀ i, X i → Closed) (s : Set A) (c : A → Closed)
    (h : ∀ t ∈ s, ∃ (i : I) (f : A → X i), ContinuousWithinAt f s t ∧
      (classOf i ∘ f) =ᶠ[𝓝[s] t] c) :
    letI := finalTopology classOf
    ContinuousOn c s := by
  let _ := finalTopology classOf
  intro t ht
  obtain ⟨i, f, hf, he⟩ := h t ht
  have hi : Continuous (classOf i) :=
    (continuous_coinduced_rng : Continuous (evaluation classOf)).comp continuous_sigmaMk
  exact (hi.continuousAt.comp_continuousWithinAt hf).congr_of_eventuallyEq
    he.symm (he.eq_of_nhdsWithin ht).symm

end GeometricAmplitude

namespace Spatial.Germ.Outward.Realization.ClosedRepresentatives

open CategoryTheory GeometricAmplitude

universe w u v e h i j l n z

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
  (K : (assembly.bordismGluing C₀).bordisms.Cylinders)

/-- Continuity of the 𝓧-isomorphism class of S¹_β × B for β > 0. -/
abbrev ClassThermal : Prop :=
  letI := finalTopology (U₀.value C₀)
  K.Thermal

/-- The ordinary trace identifies the ends after twisting the outgoing boundary.
Near each β > 0 use a continuous family on one fixed manifold. -/
def LocalCylinderTraceRepresentatives : Prop :=
  ∀ (A : Boundary.{w} Component) (t : ℝ), 0 < t →
    ∃ (i : I) (xStructure : ℝ → X₀ i), ContinuousAt xStructure t ∧
      ∀ᶠ s in 𝓝 t, ∀ hs : 0 < s,
        regionData.IsSupertrace forgetArrow (relabelOutgoing hermitianData (Boundary.twist
          hermitianData.twistIso A) (K.atTime A s hs)) (U₀.asClosed i (xStructure s))

variable {U₀ C₀ K}

/-- A single family on a fixed manifold gives lifts for all β > 0. -/
theorem CylinderTraceRepresentatives.toLocal (T : U₀.CylinderTraceRepresentatives C₀ K) :
    U₀.LocalCylinderTraceRepresentatives C₀ K := by
  intro A t ht
  exact ⟨T.manifold A, T.xStructure A, (T.continuous A).continuousAt (Ioi_mem_nhds ht),
    Eventually.of_forall fun s hs => T.isSupertrace A s hs⟩

/-- Local continuous lifts of the thermal classes suffice, regardless
of which representatives of each isomorphism class are used. -/
theorem thermal_of_local_lifts
    (h : ∀ (A : Boundary.{w} Component) (t : ℝ), 0 < t →
      ∃ (i : I) (xStructure : ℝ → X₀ i), ContinuousAt xStructure t ∧
        ∀ᶠ s in 𝓝 t, ∀ hs : 0 < s,
          U₀.value C₀ i (xStructure s) = (assembly.bordismGluing C₀).bordisms.bordismTrace (K.atTime A s hs)) :
    U₀.ClassThermal C₀ K := by
  intro A
  apply continuousOn_of_local_sources (U₀.value C₀)
  intro t ht
  obtain ⟨i, xStructure, hf, he⟩ := h A t ht
  refine ⟨i, xStructure, hf.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with s hs hs'
  exact (hs' hs).trans (congrArg (assembly.bordismGluing C₀).bordisms.bordismTrace (K.cyl_pos A s hs).symm)

theorem LocalCylinderTraceRepresentatives.thermal (T : U₀.LocalCylinderTraceRepresentatives C₀ K) :
    U₀.ClassThermal C₀ K := by
  apply thermal_of_local_lifts
  intro A t ht
  obtain ⟨i, xStructure, hf, he⟩ := T A t ht
  refine ⟨i, xStructure, hf, ?_⟩
  filter_upwards [he] with s hs
  intro hp
  exact congrArg C₀.identify ((ClosedUnderSupertrace.supertrace_eq_iff assembly.closedUnderSupertrace).mpr
    (hs hp)).symm

end Spatial.Germ.Outward.Realization.ClosedRepresentatives

end Wormholes

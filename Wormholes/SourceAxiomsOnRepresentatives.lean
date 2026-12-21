module

public import Wormholes.SpatialScalarAxioms

/-!
# Axioms 4.1–4.5 before passage to classes

Two closed 𝓧-manifolds give the same morphism ∅ ⟶ ∅ precisely
when they are 𝓧-isomorphic. Gluing Mⱼ to the adjoint of Mᵢ
represents the overlap Mᵢ† ∘ Mⱼ of (4.2) in the quadratic form (4.4).
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedRepresentatives

open CategoryTheory GeometricAmplitude

universe w u v e h i j l n z
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor} {hermitianLaws : hermitianData.HermitianLaws}
  {regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)} {unionData :
    Union boundaryFunctor}
  {I : Type l} {X₀ : I → Type n} [∀ i, TopologicalSpace (X₀ i)]
  {Closed : Type z} [Star Closed] [CommMonoid Closed] {assembly : regionData.Assembly forgetArrow hermitianLaws
    regionConjugation unionData}

theorem axioms_iff_onRepresentatives (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀)
    (C₀ : assembly.ClosedModel Closed)
    (ζ : ∀ i, X₀ i → ℂ) :
    U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ ↔ ConstantOnClasses
      (U₀.value C₀) ζ ∧
      AxiomsOnRepresentatives (U₀.value C₀) (assembly.bordismGluing C₀).bordisms.reflection ζ := by
  refine ⟨fun h => ⟨h.constantOnClasses C₀,h.onRepresentatives C₀⟩,?_⟩
  rintro ⟨hf,hr⟩
  constructor
  · intro i j x y f
    exact hf i j x y ((U₀.value_eq C₀ i j x y).mpr ⟨f⟩)
  · intro i j x y f
    exact hr.reality i j x y ((U₀.value_star C₀ i j x y).mpr ⟨f⟩)
  · intro i x he
    exact hr.normalized i x ((U₀.value_one C₀ i x).mpr he)
  · intro i j k x y z₀ f
    exact hr.multiplicative i j k x y z₀ ((U₀.value_pair C₀ i j k x y z₀).mpr ⟨f⟩)
  · exact hr.continuous
  · intro B n f Y x he
    apply hr.reflectionPositive B n (fun i => prepared (f i)) Y x
    intro i j
    exact congrArg C₀.identify ((ClosedUnderGluing.compose_eq_iff assembly.closedUnderGluing).mpr (he i j)).symm

end Wormholes.Spatial.Germ.Outward.Realization.ClosedRepresentatives

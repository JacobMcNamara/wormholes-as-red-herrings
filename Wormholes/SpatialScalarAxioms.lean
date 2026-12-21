module

public import Wormholes.SpatialClosedRepresentatives

/-!
# Axioms 4.1–4.5 on representatives of closed manifolds

State the conditions on ζ before passing to isomorphism classes.
Reflection positivity uses arbitrary finite families of manifolds
with boundary B, with their specified boundary identifications.
The overlap depends on these identifications.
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
variable {unionData : Union boundaryFunctor}
universe l n z
variable {I : Type l} {X₀ : I → Type n} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData}

open GeometricAmplitude

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  [∀ i, TopologicalSpace (X₀ i)]
  {ζ : ∀ i, X₀ i → ℂ}

abbrev Filling (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component)
    (A : Boundary.{w} Component) := Representative boundaryFunctor (A.sum (hermitianData.dual (emptyBoundary)))

def prepared (f : Filling boundaryFunctor hermitianData A) : BordismIsoClass boundaryFunctor hermitianData
    (emptyBoundary) A := present f.region f.boundaryIso

/-- Finite complex values on sources satisfying the conditions of
Section 4. The real part suffices in the last inequality because
conjugation of the overlap exchanges the two fillings. -/
structure Axioms (regionData : Realization boundaryFunctor componentFunctor) (forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor) (hermitianLaws : hermitianData.HermitianLaws)
    (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)) (unionData :
      Union boundaryFunctor) (ζ : ∀ i, X₀ i → ℂ) : Prop where
  invariant : ∀ i j (x : X₀ i) (y : X₀ j), (U₀.region i x ⟶ U₀.region j y) → ζ i x = ζ j y
  reality : ∀ i j (x : X₀ i) (y : X₀ j),
    (U₀.region j y ⟶ regionConjugation.functor.obj (U₀.region i x)) → ζ j y = star (ζ i x)
  normalized : ∀ i (x : X₀ i), regionData.InitialEmpty forgetArrow (U₀.asClosed i x) → ζ i x = 1
  product : ∀ i j k (x : X₀ i) (y : X₀ j) (z₀ : X₀ k),
    (U₀.region k z₀ ⟶ unionData.join (U₀.region i x) (U₀.region j y)) → ζ k z₀ = ζ i x * ζ j y
  continuous : ∀ i, Continuous (ζ i)
  positive : ∀ (B : Boundary.{w} Component) (n : ℕ) (f : Fin n → Filling boundaryFunctor hermitianData B)
    (Y : Fin n → Fin n → I) (x : ∀ i j, X₀ (Y i j)),
    (∀ i j, regionData.IsComposite forgetArrow (dagger hermitianData hermitianLaws regionConjugation (prepared
      (f i))) (prepared (f j))
      (U₀.asClosed (Y i j) (x i j))) →
    ∀ c : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (c i) * c j * ζ (Y i j) (x i j)).re

variable {U₀} (h : U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ)

include h

theorem Axioms.constantOnClasses : ConstantOnClasses (U₀.value C₀) ζ := by
  intro i j x y he
  obtain ⟨f⟩ := (U₀.value_eq C₀ i j x y).mp he
  exact h.invariant _ _ _ _ f

theorem Axioms.onRepresentatives :
    AxiomsOnRepresentatives (U₀.value C₀) (assembly.bordismGluing C₀).bordisms.reflection ζ where
  continuous := h.continuous
  normalized i x he := h.normalized i x ((U₀.value_one C₀ i x).mp he)
  multiplicative := by
    intro i j k x y z₀ he
    obtain ⟨f⟩ := (U₀.value_pair C₀ i j k x y z₀).mp he
    exact h.product i j k x y z₀ f
  reality := by
    intro i j x y he
    obtain ⟨f⟩ := (U₀.value_star C₀ i j x y).mp he
    exact h.reality i j x y f
  reflectionPositive := by
    intro B n f Y x he
    have rep (i : Fin n) : ∃ p : Filling boundaryFunctor hermitianData B, prepared p = f i := by
      obtain ⟨T,u,hu⟩ := presentation (R := boundaryFunctor) (A := B.sum (hermitianData.dual (emptyBoundary)))
        (f i)
      exact ⟨⟨T,u⟩,hu⟩
    choose p hp using rep
    apply h.positive B n p Y x
    intro i j
    rw [hp,hp]
    exact (ClosedUnderGluing.compose_eq_iff assembly.closedUnderGluing).mp
      (C₀.identify.injective (he i j).symm)

theorem Axioms.descend :
    letI := finalTopology (U₀.value C₀)
    ∃! Z : PartitionFunction (assembly.bordismGluing C₀).bordisms.reflection,
      ∀ i x, Z.ζ (U₀.value C₀ i x) = ζ i x :=
  existsUnique_partitionFunction _ _ _ (U₀.onto C₀) (h.constantOnClasses C₀) (h.onRepresentatives C₀)

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward

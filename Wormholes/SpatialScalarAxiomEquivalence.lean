module

public import Wormholes.SpatialReflectionForm

/-!
# The scalar axioms on representatives and on classes are equivalent

The reverse implication uses the exact reflection form. The
quotient topology imposes continuity precisely on the individual
source spaces. No topology on a space of degenerating manifolds
enters this comparison.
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
variable {unionData : Union boundaryFunctor}
universe l n z
variable {I : Type l} {X₀ : I → Type n} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData}

open GeometricAmplitude

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  [∀ i, TopologicalSpace (X₀ i)]
  {ζ : ∀ i, X₀ i → ℂ}

theorem axioms_iff :
    U₀.Axioms regionData forgetArrow hermitianLaws regionConjugation unionData ζ ↔
    letI := finalTopology (U₀.value C₀)
    ∃ partitionFunction : PartitionFunction (assembly.bordismGluing C₀).bordisms.reflection,
      ∀ i x, partitionFunction.ζ (U₀.value C₀ i x) = ζ i x := by
  let _ := finalTopology (U₀.value C₀)
  constructor
  · exact fun h => (h.descend C₀).exists
  rintro ⟨partitionFunction,hZ⟩
  constructor
  · intro i j x y f
    rw [← hZ, ← hZ, (U₀.value_eq C₀ i j x y).mpr ⟨f⟩]
  · intro i j x y f
    rw [← hZ, ← hZ, (U₀.value_star C₀ i j x y).mpr ⟨f⟩, map_star]
  · intro i x he
    rw [← hZ, (U₀.value_one C₀ i x).mpr he, map_one]
  · intro i j k x y z₀ f
    rw [← hZ, ← hZ, ← hZ, (U₀.value_pair C₀ i j k x y z₀).mpr ⟨f⟩, map_mul]
  · intro i
    rw [← funext (hZ i)]
    exact (continuous_iff (U₀.value C₀) partitionFunction.ζ).mp partitionFunction.continuous_ζ i
  · intro B n f Y x he c
    rw [U₀.reflection_norm C₀ partitionFunction hZ B n f Y x he c, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward

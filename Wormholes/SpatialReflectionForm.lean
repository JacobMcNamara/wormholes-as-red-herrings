module

public import Wormholes.SpatialScalarAxioms

/-!
# The full complex reflection form

For any finite list, including repetitions, the complex scalar
expression from reflection positivity is the squared norm in the
completed universal space. This also gives its imaginary part.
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
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
variable {unionData : Union boundaryFunctor}
universe l n z
variable {I : Type l} {X₀ : I → Type n} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData}

open GeometricAmplitude

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  {ζ : ∀ i, X₀ i → ℂ}

variable [TopologicalSpace Closed] (partitionFunction : PartitionFunction (assembly.bordismGluing
  C₀).bordisms.reflection)
  (hZ : ∀ i x, partitionFunction.ζ (U₀.value C₀ i x) = ζ i x)

include hZ in
theorem reflection_norm (B : Boundary.{w} Component) (n : ℕ) (f : Fin n → Filling boundaryFunctor hermitianData
    B)
    (Y : Fin n → Fin n → I) (x : ∀ i j, X₀ (Y i j))
    (he : ∀ i j, regionData.IsComposite forgetArrow (adjointBordism (prepared (f i))) (prepared (f j))
      (U₀.asClosed (Y i j) (x i j))) (c : Fin n → ℂ) :
    (∑ i, ∑ j, star (c i) * c j * ζ (Y i j) (x i j)) =
      (↑‖∑ i, c i • (partitionFunction.kernel B).ket (prepared (f i))‖ : ℂ) ^ 2 := by
  have hh (i j : Fin n) :
      inner ℂ ((partitionFunction.kernel B).ket (prepared (f i))) ((partitionFunction.kernel B).ket (prepared
        (f j))) =
      ζ (Y i j) (x i j) := by
    refine ((partitionFunction.kernel B).inner_ket _ _).trans (Eq.trans ?_ (hZ _ _))
    exact congrArg partitionFunction.ζ (congrArg C₀.identify
      ((ClosedUnderGluing.compose_eq_iff assembly.closedUnderGluing).mpr (he i j)))
  have heq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (∑ i, c i • (partitionFunction.kernel B).ket (prepared (f i)))
  erw [RCLike.ofReal_eq_complex_ofReal] at heq
  refine Eq.trans ?_ heq
  erw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  erw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [inner_smul_left, inner_smul_right, hh, Complex.star_def, mul_assoc]

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward

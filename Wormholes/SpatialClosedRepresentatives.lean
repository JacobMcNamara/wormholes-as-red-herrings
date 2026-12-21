module

public import Wormholes.SpatialBordismGluing
public import Wormholes.SpatialClosedBordismProduct

/-!
# Representatives of closed manifolds and their classes

Use the region of a closed manifold to represent a bordism ∅ ⟶ ∅.
Two representatives give the same class precisely when the regions
are isomorphic.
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

/-- The underlying manifolds index spaces of source structures.
Every interior with empty boundary is isomorphic to a represented one. -/
structure ClosedRepresentatives (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component)
    {I : Type l} (X₀ : I → Type n) where
  region : ∀ i, X₀ i → RegionIndex
  boundaryIso : ∀ i x, closedBoundary hermitianData ⟶ boundaryFunctor.obj (region i x)
  covers : ∀ (Y : RegionIndex) (_ : closedBoundary hermitianData ⟶ boundaryFunctor.obj Y), ∃ i x,
    Nonempty (region i x ⟶ Y)

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)

def asClosed (i : I) (x : X₀ i) : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary)
    (emptyBoundary) :=
  present (U₀.region i x) (U₀.boundaryIso i x)

def value (i : I) (x : X₀ i) : Closed := C₀.identify (U₀.asClosed i x)

theorem value_eq (i j : I) (x : X₀ i) (y : X₀ j) :
    U₀.value C₀ i x = U₀.value C₀ j y ↔ Nonempty (U₀.region i x ⟶ U₀.region j y) :=
  C₀.identify.injective.eq_iff.trans (closed_present_iff _ _)

theorem onto : Function.Surjective (evaluation (U₀.value C₀)) := by
  intro z
  obtain ⟨Y,p,hp⟩ := presentation (C₀.identify.symm z)
  obtain ⟨i,x,hi⟩ := U₀.covers Y p
  refine ⟨⟨i,x⟩, ?_⟩
  change C₀.identify (U₀.asClosed i x) = z
  exact C₀.identify.eq_symm_apply.mp
    (((closed_present_iff (U₀.boundaryIso i x) p).mpr hi).trans hp)

theorem value_one (i : I) (x : X₀ i) :
    U₀.value C₀ i x = 1 ↔ regionData.InitialEmpty forgetArrow (U₀.asClosed i x) := by
  rw [value, ← C₀.identify.eq_symm_apply]
  refine ⟨fun e => e.symm ▸ C₀.initial,fun h => ?_⟩
  exact ((ClosedUnderGluing.empty_compose assembly.closedUnderGluing C₀.initial (U₀.asClosed i x)).symm.trans
    (ClosedUnderGluing.closed_comm assembly.closedUnderGluing _ _)).trans
      (ClosedUnderGluing.empty_compose assembly.closedUnderGluing h _)

theorem value_star (i j : I) (x : X₀ i) (y : X₀ j) :
    U₀.value C₀ j y = star (U₀.value C₀ i x) ↔
      Nonempty (U₀.region j y ⟶ regionConjugation.functor.obj (U₀.region i x)) := by
  unfold value
  rw [← C₀.adjoint, C₀.identify.injective.eq_iff]
  exact closed_dagger_iff (hermitianLaws := hermitianLaws) (regionConjugation := regionConjugation)
    (U₀.boundaryIso i x) (U₀.boundaryIso j y)

theorem value_pair (i j k : I) (x : X₀ i) (y : X₀ j) (z₀ : X₀ k) :
    U₀.value C₀ k z₀ = U₀.value C₀ i x * U₀.value C₀ j y ↔
      Nonempty (U₀.region k z₀ ⟶ unionData.join (U₀.region i x) (U₀.region j y)) := by
  unfold value
  rw [← C₀.product, C₀.identify.injective.eq_iff]
  exact ClosedUnderGluing.closed_pair_iff assembly.closedUnderGluing assembly.unions (U₀.boundaryIso i x)
    (U₀.boundaryIso j y) (U₀.boundaryIso k z₀)

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward

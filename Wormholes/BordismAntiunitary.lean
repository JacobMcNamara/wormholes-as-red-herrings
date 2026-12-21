module

public import Wormholes.BordismTheorem

/-!
# The antiunitary 𝒯̂_B of (4.11) and the conditional formula of footnote 27

For every B, the expansion of |TFD_β⟩ in (5.13) determines
𝒯̂_B : ℋ̃_B ⟶ ℋ̃_{B̄}. It satisfies 𝒯̂_{B̄} 𝒯̂_B = 1. Here the only
identification needed is B̄̄ = B. Naturality for unitary isomorphisms
follows from naturality for bordisms by taking the limit (4.8).

A unitary isomorphism 𝓡 : B̄ ⟶ B need not exist. *If* one is given,
the composite 𝓡̂ 𝒯̂_B acts on ℋ̃_B and its square is the action of
𝓡 ∘ 𝓡̄. We use “time-reversal symmetry” only when 𝓡 is the identity
on points. No pointwise condition enters the general calculation.

The Hermitian structure ρ_B : B ⟶ B̄^∨ in (3.15) fixes B pointwise
and interchanges the two sides of B in the germ of spacetime. Its
target has the opposite arrow of time to B̄, so it gives no such 𝓡.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)


variable {cylinders ht partitionFunction}

open Filter
open scoped Topology

variable (𝒵 : cylinders.Theory.{y} ht partitionFunction)

local notation "ℋ̃" => 𝒵.evolution.stateSpace
local notation "𝒯̂" => 𝒯 𝒵

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 70000

theorem bar_exit (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData) (v : A ⟶ B)
    (f : BordismIsoClass boundaryFunctor hermitianData X A) :
    bar hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation (relabelOutgoing
      hermitianData v f) =
      relabelOutgoing hermitianData ((Boundary.map hermitianData.bar).map v)
        (bar hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation f) := by
  rw [outgoing_as_change, outgoing_as_change, bar_change, (Boundary.map hermitianData.bar).map_id]

/-- Naturality of (4.11) for a unitary isomorphism, by (4.8).
It need not preserve the chosen families of cylinders. -/
theorem 𝒯_natural_iso (u : A ⟶ B) (x : ℋ̃ A) :
    𝒯̂ B (𝒵.map u x) = 𝒵.map ((Boundary.map hermitianData.bar).map u) (𝒯̂ A x) := by
  let v := (Boundary.map hermitianData.bar).map u
  have h := 𝒵.evolution.nondegenerate A x
  have l := (𝒯̂ B).continuous.continuousAt.tendsto.comp
    ((𝒵.map u).continuous.continuousAt.tendsto.comp h)
  have r := (𝒵.map v).continuous.continuousAt.tendsto.comp
    ((𝒯̂ A).continuous.continuousAt.tendsto.comp h)
  apply tendsto_nhds_unique l
  apply r.congr'
  filter_upwards with t
  let f := cylinders.cyl A t
  change 𝒵.map v (𝒯̂ A (𝒵.evolution.op f x)) = 𝒯̂ B (𝒵.map u (𝒵.evolution.op f x))
  erw [← (canonical 𝒵).natural, ← 𝒵.post, ← 𝒵.post, ← (canonical 𝒵).natural]
  exact congrArg (fun g => 𝒵.evolution.op g (𝒯̂ A x)) (bar_exit unitaryBordisms u f).symm

theorem 𝒯_even (A : Boundary.{w} Component) (x : ℋ̃ A) :
    𝒯̂ A ((𝒵.grade A).parity x) = (𝒵.grade (conjugateBoundary A)).parity (𝒯̂ A x) := by
  rw [← (canonical 𝒵).spin_statistics, ← (canonical 𝒵).spin_statistics, 𝒯_natural_iso]
  have h : (Boundary.map hermitianData.bar).map (θ A) = θ (conjugateBoundary A) :=
    Boundary.map_twist hermitianData.bar hermitianData.twistIso hermitianData.twistIso (fun X =>
      Iso.ext (unitaryBordisms.hermitianLaws.bar_twist X)) A
  rw [h]

/-- The composite 𝓡̂ 𝒯̂_B of footnote 27, conditional on the
given 𝓡 : B̄ ⟶ B. The notation 𝖳̂ is reserved for the case where
𝓡 acts as the identity on points. -/
def 𝓡𝒯 (𝓡 : conjugateBoundary B ⟶ B) : ℋ̃ B ≃ₗᵢ⋆[ℂ] ℋ̃ B :=
  (𝒯̂ B).trans (𝒵.map 𝓡)

private theorem map_transport {M N : Boundary.{w} Component} (h : M = N) (x : ℋ̃ M) :
    HEq (𝒵.map (eqToHom h) x) x := by
  subst N
  exact heq_of_eq (𝒵.ident M x)

/-- Equation (4.11). The right hand side is the identity written
with target ℋ̃_{B̄̄}. -/
theorem 𝒯_square_eq_map (B : Boundary.{w} Component) (x : ℋ̃ B) :
    𝒯̂ (conjugateBoundary B) (𝒯̂ B x) = 𝒵.map (eqToHom (hermitianData.bar_sq_at rfl B)) x :=
  eq_of_heq (((canonical 𝒵).square B x).trans (map_transport 𝒵 (hermitianData.bar_sq_at rfl B) x).symm)

/-- For each 𝓡, naturality gives (𝓡̂ 𝒯̂_B)² = Q(𝓡 ∘ 𝓡̄). -/
theorem 𝓡𝒯_square (𝓡 : conjugateBoundary B ⟶ B) (x : ℋ̃ B) :
    𝓡𝒯 𝒵 𝓡 (𝓡𝒯 𝒵 𝓡 x) =
      𝒵.map (eqToHom (hermitianData.bar_sq_at rfl B) ≫ (Boundary.map hermitianData.bar).map 𝓡 ≫ 𝓡) x := by
  change 𝒵.map 𝓡 (𝒯̂ B (𝒵.map 𝓡 (𝒯̂ B x))) = _
  rw [𝒯_natural_iso, 𝒯_square_eq_map]
  erw [𝒵.comp, 𝒵.comp]

/-- If 𝓡 ∘ 𝓡̄ = θ_B, the square acts by fermion parity, by
spin–statistics. This is the case relevant to Pin⁺ in footnote 27. -/
theorem 𝓡𝒯_square_of_twist (𝓡 : conjugateBoundary B ⟶ B)
    (h𝓡 : eqToHom (hermitianData.bar_sq_at rfl B) ≫ (Boundary.map hermitianData.bar).map 𝓡 ≫ 𝓡 = θ B)
    (x : ℋ̃ B) : 𝓡𝒯 𝒵 𝓡 (𝓡𝒯 𝒵 𝓡 x) = (𝒵.grade B).parity x := by
  rw [𝓡𝒯_square, h𝓡, (canonical 𝒵).spin_statistics]

/-- If 𝓡 ∘ 𝓡̄ = id_B, the square is the identity. -/
theorem 𝓡𝒯_square_of_id (𝓡 : conjugateBoundary B ⟶ B)
    (h𝓡 : eqToHom (hermitianData.bar_sq_at rfl B) ≫ (Boundary.map hermitianData.bar).map 𝓡 ≫ 𝓡 = 𝟙 B)
    (x : ℋ̃ B) : 𝓡𝒯 𝒵 𝓡 (𝓡𝒯 𝒵 𝓡 x) = x := by
  rw [𝓡𝒯_square, h𝓡]
  exact 𝒵.ident B x

end Cylinders
end UnitaryBordism
end Wormholes

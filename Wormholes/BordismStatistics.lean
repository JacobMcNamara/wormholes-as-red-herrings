module

public import Wormholes.BordismTheorem

/-!
# Geometric exchange signs and the central element of the full symmetry group
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "θ" => Boundary.twist hermitianData.twistIso

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)


variable {cylinders ht partitionFunction}

variable (𝒵 : cylinders.Theory.{y} ht partitionFunction)

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 70000

/-- The Koszul sign in terms of the eigenvalues of the twists θ_A and θ_B. -/
theorem exchange_of_twist_eigenvalues (p q : Bool) (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B)
    (hx : 𝒵.map (θ A) x = if p then -x else x)
    (hy : 𝒵.map (θ B) y = if q then -y else y) :
    𝒵.map (Boundary.swap A B) (𝒵.pure A B x y) =
      (if p && q then (-1 : ℂ) else 1) • 𝒵.pure B A y x := by
  rw [(canonical 𝒵).spin_statistics] at hx hy
  exact 𝒵.swap A B p q x y hx hy

/-- The twists act by the central element (−1)^F of the symmetry group. -/
theorem central_parity :
    ∃ z : 𝒵.Aut, z ^ 2 = 1 ∧ (∀ g, z * g = g * z) ∧
      ∀ A (x : 𝒵.evolution.stateSpace A), 𝒵.action A z x = 𝒵.map (θ A) x :=
  ⟨𝒵.gradedFactorization.paritySymmetry, 𝒵.gradedFactorization.paritySymmetry_sq,
    𝒵.gradedFactorization.paritySymmetry_central, fun A x =>
    ((canonical 𝒵).spin_statistics A x).symm⟩

/-- If θ_A = 1, every state on A is even. -/
theorem bosonic (h : θ A = 𝟙 A) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.grade A).Homogeneous false x := by
  rw [SuperHilbert.Grading.homogeneous_false, ← (canonical 𝒵).spin_statistics, h]
  exact 𝒵.ident A x

theorem bosonic_exchange (ha : θ A = 𝟙 A) (hb : θ B = 𝟙 B)
    (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    𝒵.map (Boundary.swap A B) (𝒵.pure A B x y) = 𝒵.pure B A y x := by
  have e := 𝒵.swap A B false false x y (bosonic 𝒵 ha x) (bosonic 𝒵 hb y)
  simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul] using! e

/-- Ordinary exchange of x ⊗ x for every x is equivalent to θ_A acting
trivially, even if θ_A is nontrivial in the boundary groupoid. -/
theorem ordinary_exchange_iff (A : Boundary.{w} Component) :
    (∀ x : 𝒵.evolution.stateSpace A, 𝒵.map (Boundary.swap A A) (𝒵.pure A A x x) = 𝒵.pure A A x x) ↔
      ∀ x : 𝒵.evolution.stateSpace A, 𝒵.map (θ A) x = x := by
  constructor
  · intro h x
    let v := (𝒵.grade A).component true x
    have hv := (𝒵.grade A).homogeneous_component true x
    have ht : 𝒵.map (Boundary.swap A A) (𝒵.pure A A v v) = -𝒵.pure A A v v := by
      simpa only [Bool.true_and, ↓reduceIte, neg_one_smul] using! 𝒵.swap A A true true v v hv hv
    have he : 𝒵.pure A A v v = -𝒵.pure A A v v := (h v).symm.trans ht
    have hz : 𝒵.pure A A v v = 0 := by
      have hc : (2 : ℂ) • 𝒵.pure A A v v = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp he
      exact (smul_eq_zero.mp hc).resolve_left (by norm_num)
    have hn : ‖𝒵.pure A A v v‖ = ‖v‖ * ‖v‖ :=
      𝒵.gradedFactorization.pure_norm A A v v
    rw [hz, norm_zero] at hn
    have h0 : v = 0 := norm_eq_zero.mp ((mul_eq_zero.mp hn.symm).elim id id)
    have hs := (𝒵.grade A).components_sum x
    rw [show (𝒵.grade A).component true x = 0 from h0, add_zero] at hs
    rw [(canonical 𝒵).spin_statistics]
    exact hs ▸ (𝒵.grade A).homogeneous_component false x
  · intro h x
    simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul] using
      exchange_of_twist_eigenvalues 𝒵 false false x x (h x) (h x)

end Cylinders
end UnitaryBordism
end Wormholes

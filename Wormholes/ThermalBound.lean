module

public import EuclideanSemigroup.Hankel
public import Wormholes.BordismAxioms

/-!
# The thermal regularity needed by reconstruction

At a fixed boundary an upper bound on some positive-length interval
is equivalent to continuity of the scalar thermal partition function.
Reflection positivity is used before any topology on closed bordisms
is chosen.
-/

@[expose] public noncomputable section

namespace Wormholes.UnitaryBordism.Cylinders

open CategoryTheory Spatial Spatial.Germ.Outward Set
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders : unitaryBordisms.Cylinders)
    {ζ : unitaryBordisms.Closed → ℂ}

/-- For each A, the real part of ζ(S¹_t × A) is bounded above
on some nonempty open interval in t > 0. Both the interval and
the bound may depend on A. -/
def ThermalBound (ζ : unitaryBordisms.Closed → ℂ) : Prop :=
  ∀ A, ∃ a b M : ℝ, 0 < a ∧ a < b ∧
    ∀ t ∈ Ioo a b, (ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A t))).re ≤ M

/-- The inner product of |C_A(s)⟩ and |C_A(t)⟩ is ζ(S¹_{s+t} × A),
by (3.22) and the bordism trace (B.26). This uses no continuity in s or t. -/
theorem thermal_gram (h : unitaryBordisms.ScalarAxioms ζ) (A : Boundary.{w} Component)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let v := fun r => (h.kernel (unitaryBordisms.bordisms.disj A (unitaryBordisms.bordisms.bar A))).ket
      (unitaryBordisms.bordisms.ketBordism A A (cylinders.cyl A r))
    inner ℂ (v s) (v t) = ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A (s+t))) := by
  dsimp only
  erw [PositiveKernel.inner_ket, ScalarAxioms.kernel_value]
  change ζ (unitaryBordisms.bordisms.closed (unitaryBordisms.bordisms.comp
    (unitaryBordisms.bordisms.dag (unitaryBordisms.bordisms.ketBordism A A (cylinders.cyl A s)))
    (unitaryBordisms.bordisms.ketBordism A A (cylinders.cyl A t)))) = _
  rw [unitaryBordisms.bordisms.ketBordism_pairing, cylinders.cyl_pos A s hs, cylinders.cyl_pos A t ht,
    cylinders.cyl_pos A (s+t) (add_pos hs ht), cylinders.reflect, cylinders.append]

theorem thermal_continuous_iff_bound (h : unitaryBordisms.ScalarAxioms ζ) :
    (∀ A, ContinuousOn (fun t => ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A t))) (Ioi (0 : ℝ))) ↔
      cylinders.ThermalBound ζ := by
  apply forall_congr'
  intro A
  exact EuclideanSemigroup.hankel_continuous_iff (v := fun r =>
    (h.kernel (unitaryBordisms.bordisms.disj A (unitaryBordisms.bordisms.bar A))).ket
      (unitaryBordisms.bordisms.ketBordism A A (cylinders.cyl A r))) (cylinders.thermal_gram h A)

theorem compatible_topology_iff_bound :
    (∃ τ : TopologicalSpace unitaryBordisms.Closed, letI := τ
      unitaryBordisms.Axioms ζ ∧ cylinders.Thermal) ↔ unitaryBordisms.ScalarAxioms ζ ∧
        cylinders.ThermalBound ζ := by
  rw [compatible_topology_iff]
  exact and_congr_right fun h => cylinders.thermal_continuous_iff_bound h

end Wormholes.UnitaryBordism.Cylinders

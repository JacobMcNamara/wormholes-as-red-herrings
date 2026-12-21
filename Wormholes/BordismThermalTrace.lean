module

public import Wormholes.UniversalThermalBound
public import Wormholes.BordismAxioms
public import Wormholes.UnitaryBordismCollars

/-!
# The thermal bound on ℋ_B (5.16, Proposition B.12)

For β > 0 the trace of exp(−β Ĥ_B) on the universal Hilbert space
is bounded above by ζ(S¹_β × B). Here S¹_β × B = tr_Bord(C_B(β))
as in (B.26). Equality holds precisely when the disjoint union map
ℋ_B ⊗ ℋ_{B̄} → ℋ_{B ⊔ B̄} is surjective. For fixed B this condition
is independent of β.
-/

@[expose] public noncomputable section

namespace Wormholes.UnitaryBordism.Cylinders

open CategoryTheory Spatial Spatial.Germ.Outward TracePairingData TracePairingData.BoundaryOps
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders : unitaryBordisms.Cylinders)
    [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal) {ζ : unitaryBordisms.Closed → ℂ} (hζ : unitaryBordisms.Axioms ζ)

local notation "bordismIdentities" => cylinders.diagrams ht
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

/-- The trace of the cylinder operator on the universal Hilbert space for β > 0. -/
def thermalTrace (A : Boundary.{w} Component) (β : ℝ) : ℝ :=
  universalTrace unitaryBordisms.bordisms.spatial hζ.partition
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds (cylinders.collars ht) A β

theorem thermal_trace_eq_iff_surjective (A : Boundary.{w} Component) {β : ℝ} (hβ : 0 < β) :
    (cylinders.thermalTrace ht hζ A β : ℂ) = ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A β)) ↔
      Function.Surjective (disjointIsometry (bordismIdentities).laws.glue
        (bordismIdentities).laws.ketBoundaryIsos
        hζ.partition A (conjugateBoundary A)) :=
  universalTrace_eq_amplitude_iff hζ.partition (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds
    (bordismIdentities).laws.glue (bordismIdentities).laws.ketBoundaryIsos (cylinders.geometry ht).unitorLaws
      A hβ

/-- Proposition B.12 for the same input as categorical reconstruction.
The trace is the unconditional sum of diagonal matrix elements in any
orthonormal basis, and equality tests just the indicated pair. -/
theorem thermal_trace_bound (A : Boundary.{w} Component) {β : ℝ} (hβ : 0 < β) :
    (∀ {ι : Type*} (e : HilbertBasis ι ℂ (hζ.partition.kernel A).Hilbert),
      HasSum (fun i => inner ℂ (e i) (unitaryBordisms.bordisms.spatial.action hζ.partition
        (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds (cylinders.cyl A β) (e i)))
        (cylinders.thermalTrace ht hζ A β : ℂ)) ∧
    cylinders.thermalTrace ht hζ A β ≤ (ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A β))).re ∧
    ((cylinders.thermalTrace ht hζ A β : ℂ) = ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A β)) ↔
      Function.Surjective (disjointIsometry (bordismIdentities).laws.glue
        (bordismIdentities).laws.ketBoundaryIsos
        hζ.partition A (conjugateBoundary A))) :=
  ⟨fun e => universalTrace_hasSum unitaryBordisms.bordisms.spatial hζ.partition
      (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds (cylinders.collars ht) A e hβ,
   universalTrace_le unitaryBordisms.bordisms.spatial hζ.partition
      (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds (cylinders.collars ht) A hβ,
   cylinders.thermal_trace_eq_iff_surjective ht hζ A hβ⟩

/-- Equality in (5.16) for one β > 0 implies equality for every β > 0 at the same B. -/
theorem thermal_trace_eq_iff (A : Boundary.{w} Component) {s t : ℝ} (hs : 0 < s) (ht' : 0 < t) :
    (cylinders.thermalTrace ht hζ A s : ℂ) = ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A s)) ↔
      (cylinders.thermalTrace ht hζ A t : ℂ) = ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A t)) :=
  (cylinders.thermal_trace_eq_iff_surjective ht hζ A hs).trans
    (cylinders.thermal_trace_eq_iff_surjective ht hζ A ht').symm

end Wormholes.UnitaryBordism.Cylinders

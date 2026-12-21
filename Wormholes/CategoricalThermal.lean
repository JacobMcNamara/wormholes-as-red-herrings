module

public import Wormholes.CategoricalReconstruction
public import Wormholes.BordismRegularity

/-!
# Reconstruction from a single bound for each boundary

These are corollaries of the categorical theorem for a partition function
on algebraic closed bordisms. The topology in the conclusion is auxiliary.
For a prescribed geometric topology, use `theorem_1_1` or
`theorem_1_1_of_gluing` to retain that topology.
-/

@[expose] public noncomputable section

namespace Wormholes.UnitaryBordism.Cylinders

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z s w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders : unitaryBordisms.Cylinders)
    {ζ : unitaryBordisms.Closed → ℂ}

/-- Reconstruction with only the scalar thermal continuity hypothesis. -/
theorem theorem_1_1_of_thermal (hζ : unitaryBordisms.ScalarAxioms ζ)
    (h : ∀ A, ContinuousOn (fun t => ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A t)))
      (Set.Ioi (0 : ℝ))) :
    ∃ τ : TopologicalSpace unitaryBordisms.Closed, letI := τ
      ∃ hz : unitaryBordisms.Axioms ζ, ∃ ht : cylinders.Thermal,
        cylinders.Realization.{y,s} ht hz.partition ∧ cylinders.Reconstruction.{y,z} ht hz.partition := by
  obtain ⟨τ,hz,ht⟩ := (compatible_topology_iff cylinders).mpr ⟨hζ,h⟩
  let := τ
  exact ⟨τ,hz,ht,cylinders.theorem_1_1 ht hz⟩

/-- No topology on bordisms or continuity assumption is needed if the
thermal partition function is bounded above on one open interval per
boundary. All three conclusions and the fiber functor are retained. -/
theorem theorem_1_1_of_bound (hζ : unitaryBordisms.ScalarAxioms ζ) (h : cylinders.ThermalBound ζ) :
    ∃ τ : TopologicalSpace unitaryBordisms.Closed, letI := τ
      ∃ hz : unitaryBordisms.Axioms ζ, ∃ ht : cylinders.Thermal,
        cylinders.Realization.{y,s} ht hz.partition ∧ cylinders.Reconstruction.{y,z} ht hz.partition :=
  cylinders.theorem_1_1_of_thermal hζ ((cylinders.thermal_continuous_iff_bound hζ).mpr h)

/-- Equivalently, assume just convergence of the diagonal closed amplitudes
obtained by inserting a short collar into the double of each preparation. -/
theorem theorem_1_1_of_diagonalLimit (hζ : unitaryBordisms.ScalarAxioms ζ) (h : cylinders.DiagonalLimit ζ) :
    ∃ τ : TopologicalSpace unitaryBordisms.Closed, letI := τ
      ∃ hz : unitaryBordisms.Axioms ζ, ∃ ht : cylinders.Thermal,
        cylinders.Realization.{y,s} ht hz.partition ∧ cylinders.Reconstruction.{y,z} ht hz.partition :=
  cylinders.theorem_1_1_of_bound hζ (cylinders.thermalBound_of_diagonalLimit h)

end Wormholes.UnitaryBordism.Cylinders

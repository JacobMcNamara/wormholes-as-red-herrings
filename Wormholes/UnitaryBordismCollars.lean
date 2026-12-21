module

public import Wormholes.UnitaryBordism
public import Wormholes.GluingChain
public import Wormholes.SpatialOutwardGeometry

/-!
# Gluing identities for positive cylinders

The two contraction identities follow from the semigroup, symmetry,
disjoint union, conjugation and cutting properties of the cylinders
of §3.2.1. The proof uses no continuity assumption.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}


namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

theorem coherent : unitaryBordisms.bordismGluing.Coherent :=
  ⟨unitaryBordisms.gluing.symm,unitaryBordisms.gluing.assoc,unitaryBordisms.gluing.unit_left⟩

namespace Cylinders

variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders)

theorem straight (A : Boundary.{w} Component) (t : ℝ) (ht : 0 < t) :
    unitaryBordisms.bordismGluing.six cylinders.toCylinders A t = cylinders.cyl A (6*t) := by
  refine (unitaryBordisms.gluing.straighten unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
    unitaryBordisms.monoidal (A := A)
    (cylinders.cyl A t) (cylinders.cyl A t) (cylinders.cyl A (t+t)) (cylinders.cyl A (t+t))).trans ?_
  let B := unitaryBordisms.bordisms
  have ht' := add_pos ht ht
  have ht'' := add_pos ht' ht'
  change B.comp (B.dag (cylinders.cyl A (t+t)))
    (B.comp (B.comp (cylinders.cyl A t) (B.dag (cylinders.cyl A t))) (cylinders.cyl A (t+t))) = _
  rw [show 6*t = t+t+((t+t)+(t+t)) by ring, cylinders.cyl_pos _ _ ht, cylinders.cyl_pos _ _ ht',
    cylinders.cyl_pos _ _ (add_pos ht' ht'')]
  erw [cylinders.reflect, cylinders.reflect, ← cylinders.append, ← cylinders.append, ← cylinders.append]

variable [TopologicalSpace unitaryBordisms.Closed] (ht : cylinders.Thermal)

theorem cylinderContractions : Bordisms.CylinderContractions
    (unitaryBordisms.bordismGluing.geometry cylinders.toCylinders ht cylinders.stable
      unitaryBordisms.coherent) :=
  (unitaryBordisms.bordismGluing.local_iff_tests cylinders.toCylinders ht cylinders.stable
    unitaryBordisms.coherent).mp
    (fun A t h => ⟨t/2, half_pos h, half_lt_self h, cylinders.straight A _ (half_pos h)⟩)

abbrev ops := unitaryBordisms.bordismGluing.ops cylinders.toCylinders ht cylinders.stable
abbrev geometry := unitaryBordisms.bordismGluing.geometry cylinders.toCylinders ht cylinders.stable
    unitaryBordisms.coherent

/-- The gluing identities obtained from non-unital rigidity. -/
theorem diagrams : Bordisms.Diagrams (cylinders.geometry ht) :=
  (unitaryBordisms.bordismGluing.bordismIdentities cylinders.toCylinders ht cylinders.stable
    unitaryBordisms.coherent (cylinders.cylinderContractions ht)).diagrams

end Cylinders

end UnitaryBordism
end Wormholes

module

public import Wormholes.BordismAxioms
public import Wormholes.BordismContinuity
public import Wormholes.BordismTheorem
public import Wormholes.BordismFiber
public import Wormholes.GluingRigidity
public import Wormholes.GluingByPairsEquiv

/-!
# Theorem 1.1 via the completed baby universe category

Work at the level of a unitary bordism category. The ambient groupoids
may have arbitrary automorphisms. Disjoint union of preparations is lax.
GluingByPairs.actionEquiv identifies the local and global gluing
formulations. The scalar input is only a function on closed bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z s w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}


namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders.diagrams ht

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

/-- The W*-Cauchy completion at sum universe s. -/
abbrev BabyUniverse := (bordismIdentities).BabyUniverse.{s} partitionFunction

/-- One coherent symmetric fiber functor on the completion, including
the comparison with *every* boundary QFT at the indicated level. -/
abbrev Realization : Prop := (bordismIdentities).FiberRealization.{s,y} partitionFunction

/-- The construction in §9. Restriction of the fiber functor to
bordisms gives the QFT for (a), as in (9.4). `ofTheory` combines
this with the conclusions for arbitrary QFTs in (b) and (c). -/
theorem via_baby_universe :
    cylinders.Realization.{y,s} ht partitionFunction ∧ cylinders.Reconstruction.{y,z} ht partitionFunction := by
  have h := (bordismIdentities).fiberRealization.{s,y} partitionFunction
  refine ⟨h,?_⟩
  obtain ⟨_,_,⟨Q,_⟩,_⟩ := h
  exact cylinders.ofTheory ht partitionFunction Q

variable {ζ : unitaryBordisms.Closed → ℂ}

/-- Theorem 1.1 for the given bordisms. Besides the partition function
axioms, including continuity of ζ, this uses continuity of
β ↦ tr_Bord C_B(β) for β > 0. -/
theorem theorem_1_1 (hζ : unitaryBordisms.Axioms ζ) :
    cylinders.Realization.{y,s} ht hζ.partition ∧ cylinders.Reconstruction.{y,z} ht hζ.partition :=
  cylinders.via_baby_universe ht hζ.partition

/-- In addition to the axioms on ζ, assume that M ↦ M† ∘ M is
continuous on preparations and that β ↦ |C_B(β)⟩_Bord is continuous
for β > 0. These imply continuity of β ↦ tr_Bord C_B(β). -/
theorem theorem_1_1_of_gluing [∀ A, TopologicalSpace (unitaryBordisms.bordisms.Hom
    unitaryBordisms.bordisms.empty A)]
    (glue : ∀ A, Continuous (fun x : unitaryBordisms.bordisms.Hom unitaryBordisms.bordisms.empty A =>
      unitaryBordisms.bordisms.closed (unitaryBordisms.bordisms.comp (unitaryBordisms.bordisms.dag x) x)))
    (length : ∀ A, ContinuousOn (fun t => unitaryBordisms.bordisms.ketBordism A A (cylinders.cyl A t))
      (Set.Ioi (0 : ℝ)))
    (hζ : unitaryBordisms.Axioms ζ) :
    let h := cylinders.toCylinders.thermal_of_double glue length
    cylinders.Realization.{y,s} h hζ.partition ∧ cylinders.Reconstruction.{y,z} h hζ.partition :=
  cylinders.theorem_1_1 _ hζ

end Cylinders

end UnitaryBordism
end Wormholes

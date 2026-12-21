module

public import Wormholes.LiftFaithful
public import Wormholes.EuclideanEvolutionSymmetry
public import Wormholes.MultiplierNaturality

/-!
# Part (c) and intertwiners from the tensor unit

Under ℋ̃_∅ ≃ ℂ, a bounded map L : ℋ̃_∅ → ℋ̃_B is determined
by L(1). It intertwines the group actions precisely when L(1)
is invariant. For morphisms from ∅ in 𝒞_BU^vN the possible
L(1) form the closed span of the states prepared by bordisms.

Thus part (c) is equivalent to fullness on morphisms from the
tensor unit. This file proves the equivalence. For the equality
of the two subspaces in the reconstructed QFT see `invariance`
in `BordismReconstruction`.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)

/-- Write x ∈ ℋ̃_∅ in terms of 1 ∈ ℂ using (4.9). -/
theorem empty_eq_smul_one (x : evolution.stateSpace spatial.empty) :
    (evolution.emptyUnitary x) • evolution.one = x := by
  apply evolution.emptyUnitary.injective
  simp [one]

/-- A bounded linear map from ℋ̃_∅ is determined by its value at 1. -/
theorem hom_from_empty_ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {U V : evolution.stateSpace spatial.empty →L[ℂ] Y} (h : U evolution.one = V evolution.one) : U = V := by
  ext x
  rw [← evolution.empty_eq_smul_one x, map_smul, map_smul, h]

variable (C : evolution.SymmetryConstraints)

/-- The full symmetry action on the tensor-unit space is trivial, since it is
linear and fixes 1. -/
theorem symmetry_fixes_empty (g : evolution.SymmetryGroup C) (x : evolution.stateSpace spatial.empty) :
    evolution.symmetryAction C spatial.empty g x = x := by
  calc
    evolution.symmetryAction C spatial.empty g x =
        evolution.symmetryAction C spatial.empty g ((evolution.emptyUnitary x) •
          evolution.one) := by rw [evolution.empty_eq_smul_one]
    _ = (evolution.emptyUnitary x) • evolution.one := by rw [map_smul, evolution.symmetry_fixes_one]
    _ = x := evolution.empty_eq_smul_one x

/-- The bounded map out of the actual tensor unit determined by a vector. -/
def unitPreparation {B : Obj} (v : evolution.stateSpace B) : evolution.stateSpace spatial.empty →L[ℂ]
    evolution.stateSpace B :=
  (scalarPreparation v).comp evolution.emptyUnitary.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem unitPreparation_apply {B : Obj} (v : evolution.stateSpace B) (x : evolution.stateSpace spatial.empty) :
    evolution.unitPreparation v x = (evolution.emptyUnitary x) • v := rfl

@[simp]
theorem unitPreparation_one {B : Obj} (v : evolution.stateSpace B) :
    evolution.unitPreparation v evolution.one = v := by
  simp [unitPreparation_apply, one]

/-- A map out of the actual tensor unit is an intertwiner exactly when its
value at 1 is invariant. -/
theorem unit_intertwines_iff_one_fixed {B : Obj}
    (W : evolution.stateSpace spatial.empty →L[ℂ] evolution.stateSpace B) :
    (∀ g x, evolution.symmetryAction C B g (W x) = W (evolution.symmetryAction C spatial.empty g x)) ↔
      W evolution.one ∈ fixedSubspace (evolution.symmetryAction C B) := by
  rw [mem_fixedSubspace_iff]
  constructor
  · intro h g
    simpa only [evolution.symmetry_fixes_one] using h g evolution.one
  · intro h g x
    rw [evolution.symmetry_fixes_empty]
    calc
      evolution.symmetryAction C B g (W x) =
          evolution.symmetryAction C B g (W ((evolution.emptyUnitary x) •
            evolution.one)) := by rw [evolution.empty_eq_smul_one]
      _ = (evolution.emptyUnitary x) • W evolution.one := by rw [map_smul, map_smul, h g]
      _ = W x := by rw [← map_smul, evolution.empty_eq_smul_one]

variable (traceFolds : bordisms.TraceFolds) (K : ∀ A B, HomKetData.{h,hb,e} evolution A B)

/-- Naturality extends from all Euclidean evolution operators to every lift of a
double-commutant arrow, for each element of the full symmetry group. -/
theorem symmetry_intertwines_lift {A B : Obj}
    {leftFamily : bordisms.LeftFamily partitionFunction A B} (hT : InBicommutant partitionFunction traceFolds
      leftFamily) (g : evolution.SymmetryGroup C) :
    (evolution.symmetryAction C B g).comp (lift K hT) =
      (lift K hT).comp (evolution.symmetryAction C A g) := by
  apply lift_natural_of_op_natural K K (fun B => evolution.symmetryAction C B g) traceFolds
  intro A B f
  ext x
  exact evolution.symmetry_intertwines_op C g f x

/-- Exact reduction of invariant-state completeness to fullness on bounded
intertwiners from the tensor unit. Neither side is proved unconditionally:
the right-hand existence statement is the remaining reconstruction result. -/
theorem prepared_eq_fixed_iff_unit_fullness (B : Obj) :
    preparedSubspace (evolution.prepare B) = fixedSubspace (evolution.symmetryAction C B) ↔
      ∀ W : evolution.stateSpace spatial.empty →L[ℂ] evolution.stateSpace B,
        (∀ g x, evolution.symmetryAction C B g (W x) =
          W (evolution.symmetryAction C spatial.empty g x)) →
        ∃ leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B, ∃ hT :
          InBicommutant partitionFunction traceFolds leftFamily, lift K hT = W := by
  constructor
  · intro heq W hW
    have hfixed := (evolution.unit_intertwines_iff_one_fixed C W).mp hW
    have hprepared : W evolution.one ∈ preparedSubspace (evolution.prepare B) := by
      rw [heq]
      exact hfixed
    have hrange : W evolution.one ∈ Set.range
        (fun leftFamily : {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B // InBicommutant
          partitionFunction traceFolds leftFamily} =>
          lift K leftFamily.property evolution.one) := by
      rw [range_lift_one_eq_preparedSubspace K]
      exact hprepared
    obtain ⟨⟨leftFamily, hT⟩, hv⟩ := hrange
    exact ⟨leftFamily, hT, evolution.hom_from_empty_ext hv⟩
  · intro hfull
    apply le_antisymm (evolution.preparedSubspace_le_symmetryFixed C B)
    intro v hv
    have hW : ∀ g x,
        evolution.symmetryAction C B g (evolution.unitPreparation v x) =
          evolution.unitPreparation v (evolution.symmetryAction C spatial.empty g x) := by
      apply (evolution.unit_intertwines_iff_one_fixed C (evolution.unitPreparation v)).mpr
      simpa only [evolution.unitPreparation_one] using hv
    obtain ⟨leftFamily, hT, hlift⟩ := hfull (evolution.unitPreparation v) hW
    have hrange : v ∈ Set.range
        (fun leftFamily : {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B // InBicommutant
          partitionFunction traceFolds leftFamily} =>
          lift K leftFamily.property evolution.one) := by
      refine ⟨⟨leftFamily, hT⟩, ?_⟩
      change lift K hT evolution.one = v
      rw [hlift, evolution.unitPreparation_one]
    rw [range_lift_one_eq_preparedSubspace K] at hrange
    exact hrange

end Wormholes.TracePairingData.EuclideanEvolution

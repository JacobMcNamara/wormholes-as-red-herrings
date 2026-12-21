module

public import Wormholes.SectorAction
public import Wormholes.RepresentativeFixed
public import Wormholes.BosonicDisplacement
public import Wormholes.SectorParity

/-!
# An equivalent condition for Theorem 1.1(c)

The equality of the invariant subspace with the closed span of manifold
states is equivalent to the following condition. For μ ≠ ∅, every
x ∈ 𝒵(μ) admits a symmetry g with ‖g_μ x − x‖ ≥ ‖x‖. The implication
from (c) uses the point of least norm in the closed convex hull of the
orbit. For a fermionic sector, fermion parity gives 2‖x‖ directly.

`ComponentDisplacement` expresses the bound by finite systems of tests
of (9.12). In `InvariantStates` the bound is deduced from (c).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- A displacement bound remains feasible when it is weakened. -/
theorem componentDisplacement_mono (i : sectors.Index) (x : 𝒵.sectorFiber sectors i) {ε δ : ℝ}
    (h : 𝒵.ComponentDisplacement sectors i x ε) (hδε : δ ≤ ε) :
    𝒵.ComponentDisplacement sectors i x δ := by
  obtain ⟨g, hg⟩ := (𝒵.componentDisplacement_iff sectors i x ε).mp h
  exact (𝒵.componentDisplacement_iff sectors i x δ).mpr ⟨g, hδε.trans hg⟩

/-- Nonzero norm displacement supplies a symmetry that moves the vector. -/
theorem moved_of_componentDisplacement_norm (i : sectors.Index) (x : 𝒵.sectorFiber sectors i)
    (hx : x ≠ 0) (h : 𝒵.ComponentDisplacement sectors i x ‖x‖) :
    ∃ g : 𝒵.Aut, 𝒵.action (sectors.rep i).obj g x.val ≠ x.val := by
  obtain ⟨g, hg⟩ := (𝒵.componentDisplacement_iff sectors i x ‖x‖).mp h
  refine ⟨g, fun he => ?_⟩
  have hs : 𝒵.sectorAction sectors i g x = x := Subtype.ext he
  rw [hs, dist_self] at hg
  exact (not_le_of_gt (norm_pos_iff.mpr hx)) hg

/-- The criterion in terms of the finite systems, for all μ ≠ ∅. -/
theorem invariantStates_iff_componentDisplacement :
    𝒵.InvariantStates ↔ ∀ i : sectors.Index, i ≠ sectors.unitIndex spatial →
      ∀ x : 𝒵.sectorFiber sectors i, 𝒵.ComponentDisplacement sectors i x ‖x‖ := by
  constructor
  · intro h i hi x
    have hmove := (𝒵.invariantStates_iff_sectors sectors).mp h
    apply (𝒵.componentDisplacement_iff sectors i x ‖x‖).mpr
    apply exists_unitary_displacement_ge_norm (𝒵.sectorAction sectors i) x
    intro y hy
    have hy0 : y = 0 := by
      by_contra hne
      obtain ⟨g, hg⟩ := hmove i hi y hne
      exact hg (congrArg Subtype.val (hy g))
    rw [hy0, inner_zero_left]
  · intro h
    apply (𝒵.invariantStates_iff_sectors sectors).mpr
    intro i hi x hx
    exact 𝒵.moved_of_componentDisplacement_norm sectors i x hx (h i hi x)

/-- Fermion parity solves all the equations and sends an odd x to −x. -/
theorem componentDisplacement_of_odd (i : sectors.Index) (x : 𝒵.sectorFiber sectors i)
    (hx : (𝒵.gradedTensor.grade (sectors.rep i).obj).Homogeneous true x.val) :
    𝒵.ComponentDisplacement sectors i x (2 * ‖x‖) := by
  apply (𝒵.componentDisplacement_iff sectors i x (2 * ‖x‖)).mpr
  refine ⟨𝒵.gradedTensor.paritySymmetry, ?_⟩
  change 2 * ‖x.val‖ ≤ dist ((𝒵.gradedTensor.grade (sectors.rep i).obj).parity x.val) x.val
  rw [𝒵.parity_displacement, (𝒵.gradedTensor.grade (sectors.rep i).obj).component_of_homogeneous hx true]
  simp

/-- It suffices to test even x in 𝒵(μ) for μ ≠ ∅. -/
theorem invariantStates_iff_even_componentDisplacement :
    𝒵.InvariantStates ↔ ∀ i : sectors.Index, i ≠ sectors.unitIndex spatial →
      ∀ x : 𝒵.sectorFiber sectors i, (𝒵.gradedTensor.grade (sectors.rep i).obj).Homogeneous false x.val →
        𝒵.ComponentDisplacement sectors i x ‖x‖ := by
  constructor
  · intro h i hi x _
    exact (𝒵.invariantStates_iff_componentDisplacement sectors).mp h i hi x
  · intro h
    apply (𝒵.invariantStates_iff_sectors sectors).mpr
    intro i hi x hx
    by_cases he : (𝒵.gradedTensor.grade (sectors.rep i).obj).Homogeneous false x.val
    · exact 𝒵.moved_of_componentDisplacement_norm sectors i x hx (h i hi x he)
    · exact ⟨𝒵.gradedTensor.paritySymmetry, he⟩

/-- Each simple object has a definite fermion parity. It therefore
suffices to test the bosonic μ ≠ ∅. -/
theorem invariantStates_iff_even_sectors_componentDisplacement :
    𝒵.InvariantStates ↔ ∀ i : sectors.Index, i ≠ sectors.unitIndex spatial →
      (∀ x : 𝒵.sectorFiber sectors i, (𝒵.gradedTensor.grade (sectors.rep i).obj).Homogeneous false x.val) →
      ∀ x : 𝒵.sectorFiber sectors i, 𝒵.ComponentDisplacement sectors i x ‖x‖ := by
  constructor
  · intro h i hi _ x
    exact (𝒵.invariantStates_iff_componentDisplacement sectors).mp h i hi x
  · intro h
    apply (𝒵.invariantStates_iff_componentDisplacement sectors).mpr
    intro i hi x
    obtain ⟨b, hb⟩ := 𝒵.sector_homogeneous (sectors.rep i) (sectors.minimal i)
    cases b
    · exact h i hi hb x
    · exact 𝒵.componentDisplacement_mono sectors i x (𝒵.componentDisplacement_of_odd sectors i x (hb x))
        (by nlinarith [norm_nonneg x])

end Wormholes.TracePairingData.Realization

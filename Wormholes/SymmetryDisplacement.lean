module
public import Wormholes.SectorTests

/-!
# Detecting vectors outside the G-invariant subspace

The compactness argument of part (b) also permits a closed inequality
‖Û_B(g)x − x‖ ≥ ε. The same positive ε must work for all finite
subsystems, though the unitary intertwiner can depend on the subsystem.
We prove that this condition is equivalent to some element of G
acting nontrivially on x.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization
variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)


def FiniteDisplacement (B : Obj) (x : 𝒵.evolution.stateSpace B) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s : Finset {i : 𝒵.CompatibilityEquation // 𝒵.OnMinimalImages i},
    ∃ u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution, ε ≤ dist (u.app B x) x ∧
      ∀ t ∈ s, 𝒵.satisfies 𝒵 u t.val

theorem moved_iff (B : Obj) (x : 𝒵.evolution.stateSpace B) :
    (∃ g : 𝒵.Aut, 𝒵.action B g x ≠ x) ↔ 𝒵.FiniteDisplacement B x := by
  constructor
  · rintro ⟨g, hg⟩
    have h := (𝒵.gradedTensor.compatible_iff _).mp ((𝒵.evolution.symmetrySystem
      𝒵.gradedTensor.constraints).operator_compatible g)
    refine ⟨dist (𝒵.action B g x) x, dist_pos.mpr hg, fun s =>
      ⟨⟨(𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operator g, h.1, h.2.1⟩, le_rfl, ?_⟩⟩
    rintro ⟨⟨A,z⟩ | ⟨A,C,z,w⟩, _⟩ _
    · exact h.2.2.1 A z
    · exact h.2.2.2 A C z w
  · rintro ⟨ε, he, ht⟩
    let v : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution :=
      ⟨fun A => LinearIsometryEquiv.refl ℂ (𝒵.evolution.stateSpace A), rfl, fun _ _ _ _ => rfl⟩
    have hc : IsClosed {g | ε ≤ dist ((v.translate g).app B x) x} :=
      isClosed_le continuous_const ((v.continuous_translate B x).dist continuous_const)
    obtain ⟨u, hu, hs⟩ := (𝒵.compare_compact 𝒵 v
      (fun u => ε ≤ dist (u.app B x) x) hc
      (fun t : {i : 𝒵.CompatibilityEquation // 𝒵.OnMinimalImages i} => t.val)).mpr ht
    have ha := 𝒵.all_of_tests_on_sectors 𝒵 u hs
    let g : 𝒵.Aut := ⟨u.app, (𝒵.gradedTensor.compatible_iff _).mpr
      ⟨u.preservesUnit, u.natural, fun A y => ha (.parity A y),
        fun A C y z => ha (.tensor A C y z)⟩⟩
    exact ⟨g, dist_pos.mp (he.trans_le hu)⟩

theorem fixed_iff_displacement (B : Obj) :
    preparedSubspace (𝒵.evolution.prepare B) = fixedSubspace (𝒵.action B) ↔
      ∀ x : 𝒵.evolution.stateSpace B, 𝒵.FixedByMinimalProjector B x → x ∉ preparedSubspace
        (𝒵.evolution.prepare B) →
        𝒵.FiniteDisplacement B x := by
  constructor
  · intro e x _ hx
    rw [e, mem_fixedSubspace_iff] at hx
    exact (𝒵.moved_iff B x).mp (not_forall.mp hx)
  · intro h
    apply le_antisymm (𝒵.prepared_le_fixed B)
    intro x hx
    rw [mem_fixedSubspace_iff] at hx
    apply EuclideanEvolution.mem_of_minimalProjectors 𝒵.presentation identities.traceFolds B _
      (Submodule.isClosed_topologicalClosure _) x
    intro p hp
    have hfix : 𝒵.FixedByMinimalProjector B (EuclideanEvolution.lift 𝒵.presentation hp.1.mem x) :=
      ⟨p, hp, EuclideanEvolution.lift_projector_fixed 𝒵.presentation hp.1 x⟩
    by_contra hn
    obtain ⟨g, hg⟩ := (𝒵.moved_iff B _).mpr (h _ hfix hn)
    have hcomm := 𝒵.evolution.symmetry_intertwines_lift 𝒵.gradedTensor.constraints identities.traceFolds
      𝒵.presentation
      hp.1.mem g
    apply hg
    exact (DFunLike.congr_fun hcomm x).trans
      (congrArg (EuclideanEvolution.lift 𝒵.presentation hp.1.mem) (hx g))

theorem invariantStates_iff_finiteDisplacement :
    𝒵.InvariantStates ↔ ∀ B (x : 𝒵.evolution.stateSpace B), 𝒵.FixedByMinimalProjector B x →
      x ∉ preparedSubspace (𝒵.evolution.prepare B) → 𝒵.FiniteDisplacement B x := by
  constructor
  · rintro ⟨_, _, _, h⟩ B
    exact (𝒵.fixed_iff_displacement B).mp (h B)
  · intro h
    exact ⟨𝒵.compact_aut, 𝒵.hausdorff_aut, 𝒵.topological_group_aut,
      fun B => (𝒵.fixed_iff_displacement B).mpr (h B)⟩

end Realization
end Wormholes.TracePairingData

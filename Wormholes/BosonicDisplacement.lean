module

public import Wormholes.FiniteSectorDisplacement

/-!
# Reduction of invariant states to movement of even vectors

Parity is already an actual symmetry, so every vector with a nonzero odd
component has a simultaneous solution of all symmetry tests that moves it.
Consequently the remaining finite movement problem only concerns even
vectors in minimal summands outside the prepared subspace.

The minimum-norm point of the closed convex hull of a unitary orbit also
gives a quantitative equivalent condition: the finite-test displacement
can be required to be at least the distance to the prepared subspace. The
equivalences leave the even-vector feasibility problem unproved.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- A vector orthogonal to all fixed vectors of a unitary group action has
an orbit point at distance at least its norm. No compactness of the group
is needed: the closed convex hull of the orbit has a minimum-norm point. -/
theorem exists_unitary_displacement_ge_norm
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Γ] (ρ : Γ →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (hx : ∀ y : H, (∀ g, ρ g y = y) → inner ℂ y x = 0) :
    ∃ g, ‖x‖ ≤ dist (ρ g x) x := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  by_cases hx0 : x = 0
  · exact ⟨1, by simp [hx0]⟩
  let C : Set H := closedConvexHull ℝ (Set.range fun g => ρ g x)
  have hconv : Convex ℝ C := convex_closedConvexHull
  have hclosed : IsClosed C := isClosed_closedConvexHull
  have hnonempty : C.Nonempty :=
    ⟨ρ 1 x, subset_closedConvexHull (Set.mem_range_self 1)⟩
  have hstable (g : Γ) {y : H} (hy : y ∈ C) : ρ g y ∈ C := by
    have hpre : C ⊆ (ρ g) ⁻¹' C := by
      apply closedConvexHull_min
      · rintro _ ⟨k, rfl⟩
        apply subset_closedConvexHull
        exact ⟨g * k, by simp⟩
      · exact hconv.linear_preimage ((ρ g).toLinearEquiv.toLinearMap.restrictScalars ℝ)
      · exact hclosed.preimage (ρ g).continuous
    exact hpre hy
  obtain ⟨z, hz, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hnonempty hclosed.isComplete hconv (0 : H)
  have hfixed (g : Γ) : ρ g z = z := by
    have hi := (norm_eq_iInf_iff_real_inner_le_zero hconv hz).mp hmin
      (ρ g z) (hstable g hz)
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
    have hn := norm_sub_sq_real (ρ g z) z
    rw [(ρ g).norm_map, real_inner_comm] at hn
    have he : ‖ρ g z - z‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖ρ g z - z‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  have hzinner : inner ℝ x z = 0 := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, hx z hfixed]
    rfl
  by_contra hn
  push Not at hn
  have horbit (g : Γ) : ‖x‖ ^ 2 / 2 ≤ inner ℝ x (ρ g x) := by
    have hd : ‖ρ g x - x‖ < ‖x‖ := by simpa only [dist_eq_norm] using hn g
    have hd2 := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
    have he := norm_sub_sq_real (ρ g x) x
    rw [(ρ g).norm_map, real_inner_comm] at he
    nlinarith
  have hhalf : C ⊆ {y | ‖x‖ ^ 2 / 2 ≤ inner ℝ x y} := by
    apply closedConvexHull_min
    · rintro _ ⟨g, rfl⟩
      exact horbit g
    · exact (convex_Ici _).linear_preimage (innerSL ℝ x).toLinearMap
    · exact isClosed_le continuous_const (by fun_prop)
  have hzbound := hhalf hz
  simp only [Set.mem_ofPred_eq, hzinner] at hzbound
  have hnpos := norm_pos_iff.mpr hx0
  nlinarith

end Wormholes

namespace Wormholes.TracePairingData

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

/-- The closed prepared subspace is contained in the even subspace. -/
theorem prepared_even (B : Obj) {x : 𝒵.evolution.stateSpace B}
    (hx : x ∈ preparedSubspace (𝒵.evolution.prepare B)) :
    (𝒵.gradedTensor.grade B).Homogeneous false x := by
  exact (mem_fixedSubspace_iff _ _).mp (𝒵.prepared_le_fixed B hx) 𝒵.gradedTensor.paritySymmetry

/-- Parity moves a vector by twice the norm of its odd component. -/
theorem parity_displacement (B : Obj) (x : 𝒵.evolution.stateSpace B) :
    dist ((𝒵.gradedTensor.grade B).parity x) x = 2 * ‖(𝒵.gradedTensor.grade B).component true x‖ := by
  have he : (2 : ℂ) • (𝒵.gradedTensor.grade B).component true x = x - (𝒵.gradedTensor.grade B).parity x := by
    rw [Grading.component_true_apply]
    module
  rw [dist_eq_norm, norm_sub_rev, ← he, norm_smul]
  norm_num

/-- The same parity comparison satisfies every finite test set, with the
explicit displacement given by the odd component. -/
theorem finiteTests_parity_displacement (B : Obj) (x : 𝒵.evolution.stateSpace B) (s : 𝒵.FiniteEquations) :
    ∃ u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution,
      2 * ‖(𝒵.gradedTensor.grade B).component true x‖ ≤ dist (u.app B x) x ∧
      ∀ t ∈ s, 𝒵.satisfies 𝒵 u t.val := by
  let u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution :=
    ⟨fun A => (𝒵.gradedTensor.grade A).parity, 𝒵.gradedTensor.even_unit,
      fun _ _ f y => 𝒵.gradedTensor.even_op f y⟩
  refine ⟨u, (𝒵.parity_displacement B x).ge, ?_⟩
  rintro ⟨⟨A, y⟩ | ⟨A, C, y, z⟩, _⟩ _
  · rfl
  · exact 𝒵.gradedTensor.even_pure A C y z

/-- Every vector which is not even already satisfies finite movement. -/
theorem finiteDisplacement_of_not_even (B : Obj) (x : 𝒵.evolution.stateSpace B)
    (hx : ¬ (𝒵.gradedTensor.grade B).Homogeneous false x) : 𝒵.FiniteDisplacement B x := by
  refine ⟨2 * ‖(𝒵.gradedTensor.grade B).component true x‖, ?_,
    𝒵.finiteTests_parity_displacement B x⟩
  rw [← 𝒵.parity_displacement B x]
  exact dist_pos.mpr hx

/-- At each object, fixed-state equality only needs finite movement of even
vectors in minimal summands outside the prepared subspace. -/
theorem fixed_iff_even_displacement (B : Obj) :
    preparedSubspace (𝒵.evolution.prepare B) = fixedSubspace (𝒵.action B) ↔
      ∀ x : 𝒵.evolution.stateSpace B, 𝒵.FixedByMinimalProjector B x →
        (𝒵.gradedTensor.grade B).Homogeneous false x →
        x ∉ preparedSubspace (𝒵.evolution.prepare B) → 𝒵.FiniteDisplacement B x := by
  rw [𝒵.fixed_iff_displacement B]
  constructor
  · intro h x hx _ hn
    exact h x hx hn
  · intro h x hx hn
    by_cases he : (𝒵.gradedTensor.grade B).Homogeneous false x
    · exact h x hx he hn
    · exact 𝒵.finiteDisplacement_of_not_even B x he

/-- Unconditional reduction of invariant states to the finite movement
problem on even vectors in minimal summands. -/
theorem invariantStates_iff_even_finiteDisplacement :
    𝒵.InvariantStates ↔ ∀ B (x : 𝒵.evolution.stateSpace B), 𝒵.FixedByMinimalProjector B x →
      (𝒵.gradedTensor.grade B).Homogeneous false x →
      x ∉ preparedSubspace (𝒵.evolution.prepare B) → 𝒵.FiniteDisplacement B x := by
  rw [𝒵.invariantStates_iff_finiteDisplacement]
  constructor
  · intro h B x hx _ hn
    exact h B x hx hn
  · intro h B x hx hn
    by_cases he : (𝒵.gradedTensor.grade B).Homogeneous false x
    · exact h B x hx he hn
    · exact 𝒵.finiteDisplacement_of_not_even B x he

/-- Orthogonality to the actual fixed subspace gives a uniform norm-sized
displacement by one symmetry, without assuming invariant-state equality. -/
theorem exists_symmetry_displacement_ge_norm_of_orthogonal_fixed
    (B : Obj) (x : 𝒵.evolution.stateSpace B) (hx : x ∈ (fixedSubspace (𝒵.action B))ᗮ) :
    ∃ g : 𝒵.Aut, ‖x‖ ≤ dist (𝒵.action B g x) x := by
  apply exists_unitary_displacement_ge_norm
    ((𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operatorHom B) x
  intro y hy
  exact hx y ((mem_fixedSubspace_iff _ _).mpr hy)

/-- Under invariant-state equality, a vector perpendicular to the prepared
space has a symmetry displacement at least its norm. -/
theorem exists_symmetry_displacement_ge_norm (hi : 𝒵.InvariantStates)
    (B : Obj) (x : 𝒵.evolution.stateSpace B) (hx : x ∈ (preparedSubspace (𝒵.evolution.prepare B))ᗮ) :
    ∃ g : 𝒵.Aut, ‖x‖ ≤ dist (𝒵.action B g x) x := by
  apply 𝒵.exists_symmetry_displacement_ge_norm_of_orthogonal_fixed B x
  rwa [← hi.2.2.2 B]

/-- More generally, the distance from a vector to the prepared subspace is
a lower bound for some symmetry displacement whenever invariant states
are exactly the prepared states. -/
theorem exists_symmetry_displacement_ge_prepared_distance (hi : 𝒵.InvariantStates)
    (B : Obj) (x : 𝒵.evolution.stateSpace B) :
    ∃ g : 𝒵.Aut, Metric.infDist x (preparedSubspace (𝒵.evolution.prepare B) : Set (𝒵.evolution.stateSpace B)) ≤
      dist (𝒵.action B g x) x := by
  let V := preparedSubspace (𝒵.evolution.prepare B)
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let y := x - V.starProjection x
  have hy : y ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
  obtain ⟨g, hg⟩ := 𝒵.exists_symmetry_displacement_ge_norm hi B y hy
  have hp : 𝒵.action B g (V.starProjection x) = V.starProjection x :=
    (mem_fixedSubspace_iff _ _).mp
      (𝒵.prepared_le_fixed B (Submodule.starProjection_apply_mem V x)) g
  have hd : dist (𝒵.action B g y) y = dist (𝒵.action B g x) x := by
    dsimp only [y]
    rw [map_sub, hp, dist_sub_right]
  refine ⟨g, ?_⟩
  calc
    Metric.infDist x (V : Set (𝒵.evolution.stateSpace B)) = ‖y‖ := by
      rw [← V.dist_starProjection_eq_infDist, dist_eq_norm]
    _ ≤ dist (𝒵.action B g y) y := hg
    _ = dist (𝒵.action B g x) x := hd

/-- The quantitative displacement can be imposed uniformly for every
finite test set. The witnessing comparison comes from an actual symmetry. -/
theorem finiteTests_prepared_distance (hi : 𝒵.InvariantStates)
    (B : Obj) (x : 𝒵.evolution.stateSpace B) (s : 𝒵.FiniteEquations) :
    ∃ u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution,
      Metric.infDist x (preparedSubspace (𝒵.evolution.prepare B) : Set (𝒵.evolution.stateSpace B)) ≤
        dist (u.app B x) x ∧ ∀ t ∈ s, 𝒵.satisfies 𝒵 u t.val := by
  obtain ⟨g, hg⟩ := 𝒵.exists_symmetry_displacement_ge_prepared_distance hi B x
  have hc := (𝒵.gradedTensor.compatible_iff _).mp
    ((𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operator_compatible g)
  refine ⟨⟨(𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operator g, hc.1, hc.2.1⟩, hg, ?_⟩
  rintro ⟨⟨A, y⟩ | ⟨A, C, y, z⟩, _⟩ _
  · exact hc.2.2.1 A y
  · exact hc.2.2.2 A C y z

/-- A quantitative version of the even-vector reduction: the displacement
threshold is exactly the distance to the prepared subspace and is independent
of the finite test set. This is an equivalence, not a proof of feasibility. -/
theorem invariantStates_iff_even_finiteTests_prepared_distance :
    𝒵.InvariantStates ↔ ∀ B (x : 𝒵.evolution.stateSpace B), 𝒵.FixedByMinimalProjector B x →
      (𝒵.gradedTensor.grade B).Homogeneous false x →
      x ∉ preparedSubspace (𝒵.evolution.prepare B) → ∀ s : 𝒵.FiniteEquations,
        ∃ u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution,
          Metric.infDist x (preparedSubspace (𝒵.evolution.prepare B) : Set (𝒵.evolution.stateSpace B)) ≤
            dist (u.app B x) x ∧ ∀ t ∈ s, 𝒵.satisfies 𝒵 u t.val := by
  constructor
  · intro hi B x _ _ _
    exact 𝒵.finiteTests_prepared_distance hi B x
  · intro h
    apply 𝒵.invariantStates_iff_even_finiteDisplacement.mpr
    intro B x hx he hn
    refine ⟨Metric.infDist x (preparedSubspace (𝒵.evolution.prepare B) : Set (𝒵.evolution.stateSpace B)), ?_,
      h B x hx he hn⟩
    exact ((Submodule.isClosed_topologicalClosure _).notMem_iff_infDist_pos
      ⟨0, Submodule.zero_mem _⟩).mp hn

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- A non-even vector in a minimal summand also has a solution using only
the finitely many unitary blocks relevant to the tests and that summand. -/
theorem finiteSectorDisplacement_of_not_even (B : Obj) (x : 𝒵.evolution.stateSpace B)
    (hx : 𝒵.FixedByMinimalProjector B x) (he : ¬ (𝒵.gradedTensor.grade B).Homogeneous false x) :
    𝒵.FiniteSectorDisplacement sectors B x :=
  (𝒵.finiteDisplacement_iff_finiteSectorDisplacement sectors B x hx).mp
    (𝒵.finiteDisplacement_of_not_even B x he)

/-- The remaining finite-block problem is confined to even vectors in
minimal summands outside the closed prepared subspace. -/
theorem invariantStates_iff_even_finiteSectorDisplacement :
    𝒵.InvariantStates ↔ ∀ B (x : 𝒵.evolution.stateSpace B), 𝒵.FixedByMinimalProjector B x →
      (𝒵.gradedTensor.grade B).Homogeneous false x →
      x ∉ preparedSubspace (𝒵.evolution.prepare B) → 𝒵.FiniteSectorDisplacement sectors B x := by
  rw [𝒵.invariantStates_iff_even_finiteDisplacement]
  exact ⟨fun h B x hx he hn =>
      (𝒵.finiteDisplacement_iff_finiteSectorDisplacement sectors B x hx).mp (h B x hx he hn),
    fun h B x hx he hn =>
      (𝒵.finiteDisplacement_iff_finiteSectorDisplacement sectors B x hx).mpr (h B x hx he hn)⟩

end Realization
end Wormholes.TracePairingData

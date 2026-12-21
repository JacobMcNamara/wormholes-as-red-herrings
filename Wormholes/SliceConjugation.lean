module

public import Wormholes.TensorSumInPreparedSubspace
public import Wormholes.SliceDetection

/-!
# Matrix coefficients at ∅ and double conjugation

Under ℋ̃_∅ ≃ ℂ use the vector 1. The tensor of 1 and 𝒯̂_∅(1)
lies in the closed span of manifold states. Consequently the matrix coefficient
with 𝒯̂_∅(1) on both sides gives the identity, as does the coefficient
with 1 on both sides. For a general B, take the strong limits of
the operators for the identification with B̄̄ on a cylinder and its
dagger.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.Realization

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)

/-- The vector 1 ⊗ 𝒯̂_∅(1) belongs to the closed span of prepared states. -/
theorem prepared_𝒯_one :
    𝒵₁.gradedTensor.pure spatial.empty (kets.bar spatial.empty) 𝒵₁.evolution.one (𝒵₁.𝒯 spatial.empty
      𝒵₁.evolution.one) ∈
      preparedSubspace (𝒵₁.evolution.prepare (disjointUnion.obj spatial.empty (kets.bar spatial.empty))) := by
  have he : 𝒵₁.TensorSumInPreparedSubspace spatial.empty (fun _ : Unit => 𝒵₁.evolution.one) := by
    apply (𝒵₁.tensorSum_mem_iff _ _).mpr
    refine ⟨spatial.emptyKet partitionFunction, fun x => ?_⟩
    have hi : inner ℂ 𝒵₁.evolution.one x = 𝒵₁.evolution.emptyUnitary x := by
      rw [← 𝒵₁.evolution.emptyUnitary.inner_map_map]
      simp [EuclideanEvolution.one]
    simp only [SpatialData.emptyKet, EuclideanEvolution.HomKetData.action_ket, 𝒵₁.evolution.scalar,
      Equiv.apply_symm_apply, map_one, one_smul, ContinuousLinearMap.id_apply,
      Fintype.sum_unique, hi, 𝒵₁.evolution.empty_eq_smul_one]
  simpa only [TensorSumInPreparedSubspace, Fintype.sum_unique] using he

set_option synthInstance.maxHeartbeats 100000 in
/-- Taking the matrix coefficient with 𝒯̂_∅(1) on both sides acts
as the identity on bounded natural endomorphisms. -/
theorem slice_𝒯_one :
    𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 spatial.empty 𝒵₁.evolution.one) (𝒵₁.𝒯 spatial.empty 𝒵₁.evolution.one) = 1 := by
  have h := 𝒵₁.scalar_slice_of_prepared _ 𝒵₁.prepared_𝒯_one
  rw [𝒵₁.slice_tensor, 𝒵₁.slice_unit, mul_one, 𝒵₁.gradedTensor.pure_inner, 𝒵₁.inner_𝒯,
    inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one] at h
  simp [scaleEnd] at h
  exact h

/-- Moving the double-conjugation arrow onto a twice-conjugated vector
leaves precisely the original collar. -/
theorem 𝒯_square_cylinder_dagger (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (bordisms.dag (identities.twice.double A t)) (𝒵₁.𝒯 (kets.bar A) (𝒵₁.𝒯 A x)) =
      𝒵₁.evolution.op (cylinders.cyl A t) x := by
  apply ext_inner_left ℂ
  intro y
  rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_right, 𝒵₁.𝒯_square_cylinder A t ht,
    𝒵₁.inner_𝒯, 𝒵₁.inner_𝒯, ← ContinuousLinearMap.adjoint_inner_right,
    ← 𝒵₁.evolution.adjoint, cylinders.self A t ht]

/-- Both entries of a slice can be conjugated twice, even for different
realizations of the same geometric data. -/
theorem slice_𝒯_square_pair (𝒵₂ : Realization.{h'} identities partitionFunction)
    (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ (𝒵₁.𝒯 (kets.bar A) (𝒵₁.𝒯 A x))
      (𝒵₂.𝒯 (kets.bar A) (𝒵₂.𝒯 A y)) = 𝒵₁.slice 𝒵₂ x y := by
  apply 𝒵₁.slice_transfer 𝒵₂ (identities.twice.double A)
  · apply ((𝒵₁.𝒯 (kets.bar A)).continuous.continuousAt.tendsto.comp
      ((𝒵₁.𝒯 A).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate A x))).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (𝒵₁.𝒯_square_cylinder A t ht x).symm
  · apply (𝒵₂.evolution.nondegenerate A y).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (𝒵₂.𝒯_square_cylinder_dagger A t ht y).symm

theorem slice_𝒯_square (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 (kets.bar A) (𝒵₁.𝒯 A x))
      (𝒵₁.𝒯 (kets.bar A) (𝒵₁.𝒯 A x)) = 𝒵₁.slice 𝒵₁ x x :=
  𝒵₁.slice_𝒯_square_pair 𝒵₁ A x x

end Wormholes.TracePairingData.Realization

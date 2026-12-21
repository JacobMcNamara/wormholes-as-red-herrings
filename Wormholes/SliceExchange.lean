module
public import Wormholes.SliceOperator
public import Wormholes.SwapAdjoint

/-!
# Passing relabelings through slices

The transfer identity uses a strong limit on the incoming side and a
strong limit of adjoints on the outgoing side. Applied to parity it kills
all coefficients with opposite degrees. Applied to super-braiding it
identifies the two orders of the tensor coefficient. The two Koszul
signs agree because only matched degrees contribute.
-/
@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B C : Obj}

/-- A strong limit on each side suffices to transfer an identification. -/
theorem slice_transfer (f : ℝ → bordisms.Hom A B)
    (x : 𝒵₁.evolution.stateSpace A) (x' : 𝒵₁.evolution.stateSpace B) (y : 𝒵₂.evolution.stateSpace A)
      (y' : 𝒵₂.evolution.stateSpace B)
    (hx : Tendsto (fun t => 𝒵₁.evolution.op (f t) x) (𝓝[>] 0) (𝓝 x'))
    (hy : Tendsto (fun t => 𝒵₂.evolution.op (bordisms.dag (f t)) y') (𝓝[>] 0) (𝓝 y)) :
    𝒵₁.slice 𝒵₂ x' y' = 𝒵₁.slice 𝒵₂ x y := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  rw [𝒵₁.slice_inner, 𝒵₁.slice_inner]
  have hl := (𝒵₁.gradedTensor.pure B C).continuous₂.continuousAt.tendsto.comp
    (hx.prodMk_nhds (𝒵₁.evolution.nondegenerate C z))
  have hr := (𝒵₂.gradedTensor.pure A C).continuous₂.continuousAt.tendsto.comp
    (hy.prodMk_nhds (𝒵₂.evolution.nondegenerate C w))
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner ((T.val (disjointUnion.obj B C)).continuous.continuousAt.tendsto.comp hl))
  apply (hr.inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := 𝒵₁.natural_inner 𝒵₂ T (disjointUnion.pair (f t) (cylinders.cyl C t))
    (𝒵₁.gradedTensor.pure A C x z) (𝒵₂.gradedTensor.pure B C y' w)
  rw [disjointUnion.dagger, cylinders.self C t ht, 𝒵₁.gradedTensor.naturality, 𝒵₂.gradedTensor.naturality] at he
  exact he.symm

theorem parityBordism_dagger (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (bordisms.dag (identities.parityBordism A t)) x = 𝒵₁.evolution.op (identities.parityBordism
      A t) x := by
  apply ext_inner_right ℂ
  intro y
  rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left, 𝒵₁.op_parityBordism A t ht,
    𝒵₁.op_parityBordism A t ht, 𝒵₁.parity_inner, 𝒵₁.gradedTensor.even_op, ← ContinuousLinearMap.adjoint_inner_left (𝒵₁.evolution.op _),
    ← 𝒵₁.evolution.adjoint, cylinders.self A t ht]

theorem slice_parity (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ ((𝒵₁.gradedTensor.grade A).parity x) y = 𝒵₁.slice 𝒵₂ x ((𝒵₂.gradedTensor.grade A).parity y) := by
  refine 𝒵₁.slice_transfer 𝒵₂ (identities.parityBordism A) _ _ _ _ (𝒵₁.parity_strong A x) ?_
  apply (𝒵₂.parity_strong A y).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (𝒵₂.parityBordism_dagger A t ht y).symm

theorem slice_mixed_zero {p q : Bool} {x : 𝒵₁.evolution.stateSpace A} {y : 𝒵₂.evolution.stateSpace A}
    (hx : (𝒵₁.gradedTensor.grade A).Homogeneous p x) (hy : (𝒵₂.gradedTensor.grade A).Homogeneous q y)
    (hne : p ≠ q) : 𝒵₁.slice 𝒵₂ x y = 0 := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro B z w
  have he := congrArg (fun L : 𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace 𝒵₂ =>
    inner ℂ w ((L T).val B z)) (𝒵₁.slice_parity 𝒵₂ x y)
  simp only [𝒵₁.slice_inner] at he
  change inner ℂ w ((𝒵₁.slice 𝒵₂ x y T).val B z) = inner ℂ w 0
  rw [𝒵₁.slice_inner, inner_zero_right]
  cases p <;> cases q
  · exact (hne rfl).elim
  · simp only [Grading.homogeneous_false, Grading.homogeneous_true] at hx hy
    simp only [hx, hy, map_neg, neg_apply, inner_neg_left] at he
    exact neg_eq_self.mp he.symm
  · simp only [Grading.homogeneous_false, Grading.homogeneous_true] at hx hy
    simp only [hx, hy, map_neg, neg_apply, inner_neg_right] at he
    exact neg_eq_self.mp he
  · exact (hne rfl).elim

theorem slice_exchange {p q : Bool} {x : 𝒵₁.evolution.stateSpace A} {y : 𝒵₂.evolution.stateSpace A}
    {z : 𝒵₁.evolution.stateSpace B} {w : 𝒵₂.evolution.stateSpace B}
    (hx : (𝒵₁.gradedTensor.grade A).Homogeneous p x) (hy : (𝒵₂.gradedTensor.grade A).Homogeneous p y)
    (hz : (𝒵₁.gradedTensor.grade B).Homogeneous q z) (hw : (𝒵₂.gradedTensor.grade B).Homogeneous q w) :
    𝒵₁.slice 𝒵₂ (𝒵₁.gradedTensor.pure A B x z) (𝒵₂.gradedTensor.pure A B y w) =
      𝒵₁.slice 𝒵₂ (𝒵₁.gradedTensor.pure B A z x) (𝒵₂.gradedTensor.pure B A w y) := by
  let c := if p && q then (-1 : ℂ) else 1
  have hm : Tendsto (fun t => 𝒵₁.evolution.op (identities.collars.swap A B t) (𝒵₁.gradedTensor.pure A B x z))
      (𝓝[>] 0) (𝓝 (c • 𝒵₁.gradedTensor.pure B A z x)) := by
    apply (((𝒵₁.gradedTensor.pure B A).continuous₂.continuousAt.tendsto.comp
      ((𝒵₁.evolution.nondegenerate B z).prodMk_nhds (𝒵₁.evolution.nondegenerate A x))).const_smul c).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (𝒵₁.symmetry A B t ht p q x z hx hz).symm
  have hn : Tendsto (fun t => 𝒵₂.evolution.op (bordisms.dag (identities.collars.swap A B t))
    (𝒵₂.gradedTensor.pure B A w y))
      (𝓝[>] 0) (𝓝 (c • 𝒵₂.gradedTensor.pure A B y w)) := by
    apply (((𝒵₂.gradedTensor.pure A B).continuous₂.continuousAt.tendsto.comp
      ((𝒵₂.evolution.nondegenerate A y).prodMk_nhds (𝒵₂.evolution.nondegenerate B w))).const_smul c).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (𝒵₂.swap_dagger A B t ht p q y w hy hw).symm
  have he := 𝒵₁.slice_transfer 𝒵₂ (identities.collars.swap A B) _ _ _ _ hm hn
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C a b
  have h := congrArg (fun L : 𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace 𝒵₂ =>
    inner ℂ b ((L T).val C a)) he
  simp only [𝒵₁.slice_inner, map_smul, smul_apply, inner_smul_left, inner_smul_right] at h
  rw [𝒵₁.slice_inner, 𝒵₁.slice_inner]
  unfold c at h
  split at h <;> simpa using h.symm

end Realization
end Wormholes.TracePairingData

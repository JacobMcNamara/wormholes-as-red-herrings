module

public import Wormholes.TensorSumInPreparedSubspace

/-!
# The antiunitary 𝒯̂_A and Hilbert–Schmidt projectors

Suppose ∑ᵢ eᵢ ⊗ 𝒯̂_A eᵢ lies in the closed span of manifold states.
Apply the exchange bordism and let the cylinder parameter tend to
zero. By (4.8) the resulting states converge to
∑ᵢ 𝒯̂_A eᵢ ⊗ 𝒯̂_{Ā} 𝒯̂_A eᵢ. Applying the criterion of
`tensorSum_mem_iff` to an orthonormal basis of a projector's image
gives the assertion for vectors fixed by a Hilbert–Schmidt projector.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)
  {I : Type*} [Fintype I]

/-- As t ↓ 0, the operator for the cylinder from A to Ā̄ converges strongly to 𝒯̂_{Ā} 𝒯̂_A. -/
theorem tendsto_𝒯_square (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    Tendsto (fun t => 𝒵.evolution.op (identities.twice.double A t) x) (𝓝[>] 0)
      (𝓝 (𝒵.𝒯 (kets.bar A) (𝒵.𝒯 A x))) := by
  apply ((𝒵.𝒯 (kets.bar A)).continuous.continuousAt.tendsto.comp
    ((𝒵.𝒯 A).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (𝒵.𝒯_square_cylinder A t ht x).symm

/-- The exchange formula uses evenness of the sum. No condition
of homogeneity on each eᵢ is needed. -/
theorem exchange_tensorSum (A : Obj) (e : I → 𝒵.evolution.stateSpace A) (hc : 𝒵.TensorSumInPreparedSubspace A e)
    (r : ℝ) (hr : 0 < r) :
    𝒵.evolution.op (identities.twice.exchange A r)
      (∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))) =
      ∑ i, 𝒵.gradedTensor.pure (kets.bar A) (kets.bar (kets.bar A))
        (𝒵.evolution.op (cylinders.cyl (kets.bar A) r) (𝒵.𝒯 A (e i)))
        (𝒵.evolution.op (identities.twice.double A r) (e i)) := by
  have heven : (𝒵.gradedTensor.grade (disjointUnion.obj A (kets.bar A))).parity
      (∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))) =
      ∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i)) :=
    (mem_fixedSubspace_iff _ _).mp (𝒵.prepared_le_fixed _ hc) 𝒵.gradedTensor.paritySymmetry
  have heq : innerSLFlip ℂ (𝒵.evolution.op (identities.twice.exchange A r)
      (∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i)))) =
      innerSLFlip ℂ (∑ i, 𝒵.gradedTensor.pure (kets.bar A) (kets.bar (kets.bar A))
        (𝒵.evolution.op (cylinders.cyl (kets.bar A) r) (𝒵.𝒯 A (e i)))
        (𝒵.evolution.op (identities.twice.double A r) (e i))) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (𝒵.gradedTensor.pure_dense (kets.bar A) (kets.bar (kets.bar A))))
    rintro _ ⟨x, z, rfl⟩
    simp only [innerSLFlip_apply_apply]
    rw [identities.twice.inner_exchange_even 𝒵.evolution 𝒵.gradedTensor 𝒵.exchange A r hr x z _ heven]
    simp only [inner_sum, 𝒵.gradedTensor.pure_inner, ContinuousLinearMap.adjoint_inner_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← 𝒵.evolution.adjoint, cylinders.self _ r hr]
    exact mul_comm _ _
  exact ext_inner_left ℂ (fun v => DFunLike.congr_fun heq v)

/-- The closed span condition also holds for the family (𝒯̂_A eᵢ). -/
theorem tensorSum_mem_𝒯 (A : Obj) (e : I → 𝒵.evolution.stateSpace A) (hc : 𝒵.TensorSumInPreparedSubspace A e) :
    𝒵.TensorSumInPreparedSubspace (kets.bar A) (fun i => 𝒵.𝒯 A (e i)) := by
  have hlim : Tendsto
      (fun r => ∑ i, 𝒵.gradedTensor.pure (kets.bar A) (kets.bar (kets.bar A))
        (𝒵.evolution.op (cylinders.cyl (kets.bar A) r) (𝒵.𝒯 A (e i)))
        (𝒵.evolution.op (identities.twice.double A r) (e i))) (𝓝[>] 0)
      (𝓝 (∑ i, 𝒵.gradedTensor.pure (kets.bar A) (kets.bar (kets.bar A))
        (𝒵.𝒯 A (e i)) (𝒵.𝒯 (kets.bar A) (𝒵.𝒯 A (e i))))) := by
    apply tendsto_finsetSum
    intro i _
    exact (𝒵.gradedTensor.pure (kets.bar A) (kets.bar (kets.bar A))).continuous₂.continuousAt.tendsto.comp
      ((𝒵.evolution.nondegenerate (kets.bar A) (𝒵.𝒯 A (e i))).prodMk_nhds
        (𝒵.tendsto_𝒯_square A (e i)))
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← 𝒵.exchange_tensorSum A e hc r hr]
  exact 𝒵.evolution.op_mem_prepared (identities.twice.exchange A r) _ hc

/-- If some Hilbert–Schmidt projector fixes x, some Hilbert–Schmidt
projector on Ā fixes 𝒯̂_A x. -/
theorem fixedByHSProjector_𝒯 (A : Obj) (x : 𝒵.evolution.stateSpace A) (hx : 𝒵.FixedByHSProjector A x) :
    𝒵.FixedByHSProjector (kets.bar A) (𝒵.𝒯 A x) := by
  obtain ⟨n, e, he, hc, hex⟩ := 𝒵.exists_orthonormal_tensorSum_mem A x hx
  have hej : Orthonormal ℂ (fun i => 𝒵.𝒯 A (e i)) := by
    classical
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [𝒵.inner_𝒯, orthonormal_iff_ite.mp he]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  apply 𝒵.fixedByHSProjector_of_orthonormal_tensorSum_mem (kets.bar A)
    (fun i => 𝒵.𝒯 A (e i)) hej (𝒵.tensorSum_mem_𝒯 A e hc)
  have H := congrArg (𝒵.𝒯 A) hex
  simp only [map_sum, map_smulₛₗ] at H
  simpa only [𝒵.inner_𝒯, inner_conj_symm] using H

end Wormholes.TracePairingData.Realization

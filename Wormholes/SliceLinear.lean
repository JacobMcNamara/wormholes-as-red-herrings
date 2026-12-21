module

public import Wormholes.SliceOperator

/-!
# Sesquilinearity and naturality of slice operators

The slice depends linearly on its input vector and conjugate-linearly on
its testing vector. Naturality in these vectors follows by testing the
natural family on a bordism paired with a positive external cylinder and
then removing that cylinder by strong convergence.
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
    (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B : Obj}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

local instance sliceNatModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance sliceNatMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

/-- A slice is additive in its input vector. -/
theorem slice_add_left (x x' : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ (x + x') y = 𝒵₁.slice 𝒵₂ x y + 𝒵₁.slice 𝒵₂ x' y := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  change inner ℂ w ((𝒵₁.slice 𝒵₂ (x + x') y T).val C z) =
    inner ℂ w ((𝒵₁.slice 𝒵₂ x y T).val C z + (𝒵₁.slice 𝒵₂ x' y T).val C z)
  rw [inner_add_right, 𝒵₁.slice_inner, 𝒵₁.slice_inner, 𝒵₁.slice_inner]
  simp only [map_add, add_apply, inner_add_right]

/-- A slice is complex-linear in its input vector. -/
theorem slice_smul_left (c : ℂ) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ (c • x) y = c • 𝒵₁.slice 𝒵₂ x y := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  change inner ℂ w ((𝒵₁.slice 𝒵₂ (c • x) y T).val C z) =
    inner ℂ w (c • (𝒵₁.slice 𝒵₂ x y T).val C z)
  rw [inner_smul_right, 𝒵₁.slice_inner, 𝒵₁.slice_inner]
  simp only [map_smul, smul_apply, inner_smul_right]

/-- A slice is additive in its testing vector. -/
theorem slice_add_right (x : 𝒵₁.evolution.stateSpace A) (y y' : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ x (y + y') = 𝒵₁.slice 𝒵₂ x y + 𝒵₁.slice 𝒵₂ x y' := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  change inner ℂ w ((𝒵₁.slice 𝒵₂ x (y + y') T).val C z) =
    inner ℂ w ((𝒵₁.slice 𝒵₂ x y T).val C z + (𝒵₁.slice 𝒵₂ x y' T).val C z)
  rw [inner_add_right, 𝒵₁.slice_inner, 𝒵₁.slice_inner, 𝒵₁.slice_inner]
  simp only [map_add, add_apply, inner_add_left]

/-- A slice is conjugate-linear in its testing vector. -/
theorem slice_smul_right (c : ℂ) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ x (c • y) = (star c) • 𝒵₁.slice 𝒵₂ x y := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  change inner ℂ w ((𝒵₁.slice 𝒵₂ x (c • y) T).val C z) =
    inner ℂ w ((star c) • (𝒵₁.slice 𝒵₂ x y T).val C z)
  rw [inner_smul_right, 𝒵₁.slice_inner, 𝒵₁.slice_inner]
  simp only [map_smul, smul_apply, inner_smul_left, starRingEnd_apply]

/-- Moving N̂ to the other argument of the slice map replaces it by
N̂†. We use positive cylinders to approximate the identity. -/
theorem slice_natural (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace B) :
    𝒵₁.slice 𝒵₂ (𝒵₁.evolution.op f x) y = 𝒵₁.slice 𝒵₂ x (𝒵₂.evolution.op (bordisms.dag f) y) := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C z w
  rw [𝒵₁.slice_inner, 𝒵₁.slice_inner]
  have hl := (𝒵₁.gradedTensor.pure B C (𝒵₁.evolution.op f x)).continuous.continuousAt.tendsto.comp
    (𝒵₁.evolution.nondegenerate C z)
  have hr := (𝒵₂.gradedTensor.pure A C (𝒵₂.evolution.op (bordisms.dag f) y)).continuous.continuousAt.tendsto.comp
    (𝒵₂.evolution.nondegenerate C w)
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner ((T.val (disjointUnion.obj B C)).continuous.continuousAt.tendsto.comp hl))
  apply (hr.inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := 𝒵₁.natural_inner 𝒵₂ T (disjointUnion.pair f (cylinders.cyl C t))
    (𝒵₁.gradedTensor.pure A C x z) (𝒵₂.gradedTensor.pure B C y w)
  rw [disjointUnion.dagger, cylinders.self C t ht, 𝒵₁.gradedTensor.naturality, 𝒵₂.gradedTensor.naturality] at he
  exact he.symm

end Wormholes.TracePairingData.Realization

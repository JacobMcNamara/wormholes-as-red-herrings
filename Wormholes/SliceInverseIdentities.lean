module

public import Wormholes.PreparedSlice
public import Wormholes.TensorSumInPreparedSubspace

/-!
# Inverse identities for matrix coefficients

Both follow by testing a natural transformation on the sum
∑ᵢ eᵢ ⊗ 𝒯̂_A eᵢ in the closed span of manifold states.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
    (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B : Obj} {I : Type*} [Fintype I]

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 800000

local instance sliceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance sliceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance sliceInverseModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) := Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)
local instance sliceInverseMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction
local instance sliceEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance sliceEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (sliceEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance sliceEndRing : Ring (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance sliceEndNormed : NormedSpace ℂ (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance sliceEndModule : Module ℂ (𝒵₁.EndNat 𝒵₂) := (sliceEndNormed 𝒵₁ 𝒵₂).toModule
local instance sliceEndAct : MulAction ℂ (𝒵₁.EndNat 𝒵₂) :=
  (sliceEndModule 𝒵₁ 𝒵₂).toDistribMulAction.toMulAction
local instance sliceEndSMul : SMul ℂ (𝒵₁.EndNat 𝒵₂) := (sliceEndAct 𝒵₁ 𝒵₂).toSMul

def sliceInput (y : 𝒵₁.evolution.stateSpace A) : 𝒵₁.evolution.stateSpace A →ₗ[ℂ] 𝒵₁.EndNat 𝒵₁ where
  toFun x := 𝒵₁.slice 𝒵₁ x y
  map_add' x z := 𝒵₁.slice_add_left 𝒵₁ x z y
  map_smul' c x := 𝒵₁.slice_smul_left 𝒵₁ c x y

def sliceTest (x : 𝒵₁.evolution.stateSpace A) : 𝒵₁.evolution.stateSpace A →ₗ⋆[ℂ] 𝒵₁.EndNat 𝒵₁ where
  toFun y := 𝒵₁.slice 𝒵₁ x y
  map_add' y z := 𝒵₁.slice_add_right 𝒵₁ x y z
  map_smul' c y := 𝒵₁.slice_smul_right 𝒵₁ c x y

theorem slice_sum_left (v : I → 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₁ (∑ i, v i) y = ∑ i, 𝒵₁.slice 𝒵₁ (v i) y :=
  map_sum (𝒵₁.sliceInput y) _ _

theorem slice_sum_right (x : 𝒵₁.evolution.stateSpace A) (v : I → 𝒵₁.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₁ x (∑ i, v i) = ∑ i, 𝒵₁.slice 𝒵₁ x (v i) :=
  map_sum (𝒵₁.sliceTest x) _ _

/-- The conjugate slice is conjugate-linear in its first entry and linear
in its second entry. -/
def dualSlice (x y : 𝒵₁.evolution.stateSpace A) : 𝒵₁.EndNat 𝒵₁ :=
  𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 A x) (𝒵₁.𝒯 A y)

theorem dualSlice_sum_left (v : I → 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.dualSlice (∑ i, v i) y = ∑ i, 𝒵₁.dualSlice (v i) y := by
  simp only [dualSlice, map_sum, 𝒵₁.slice_sum_left]

theorem dualSlice_sum_right (x : 𝒵₁.evolution.stateSpace A) (v : I → 𝒵₁.evolution.stateSpace A) :
    𝒵₁.dualSlice x (∑ i, v i) = ∑ i, 𝒵₁.dualSlice x (v i) := by
  simp only [dualSlice, map_sum, 𝒵₁.slice_sum_right]

theorem dualSlice_smul_left (c : ℂ) (x y : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.dualSlice (c • x) y = star c • 𝒵₁.dualSlice x y := by
  simp only [dualSlice, map_smulₛₗ, 𝒵₁.slice_smul_left, starRingEnd_apply]

theorem dualSlice_smul_right (c : ℂ) (x y : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.dualSlice x (c • y) = c • 𝒵₁.dualSlice x y := by
  simp only [dualSlice, map_smulₛₗ, 𝒵₁.slice_smul_right, starRingEnd_apply, star_star]

/-- The left inverse identity for the matrix coefficients of a natural transformation. -/
theorem slice_inverse_left (e : I → 𝒵₁.evolution.stateSpace A) (he : 𝒵₁.TensorSumInPreparedSubspace A e)
    (x y : 𝒵₁.evolution.stateSpace A) (hx : ∑ i, inner ℂ (e i) x • e i = x) :
    ∑ i, 𝒵₁.slice 𝒵₁ (e i) y * 𝒵₁.dualSlice (e i) x =
      inner ℂ y x • (1 : 𝒵₁.EndNat 𝒵₁) := by
  have H := 𝒵₁.slice_prepared_left
    (∑ i, 𝒵₁.gradedTensor.pure A (kets.bar A) (e i) (𝒵₁.𝒯 A (e i)))
    (𝒵₁.gradedTensor.pure A (kets.bar A) y (𝒵₁.𝒯 A x)) he
  rw [𝒵₁.inner_tensorSum, hx, 𝒵₁.slice_sum_left] at H
  calc
    _ = ∑ i, 𝒵₁.dualSlice (e i) x * 𝒵₁.slice 𝒵₁ (e i) y := by
      apply Finset.sum_congr rfl
      intro i _
      exact (𝒵₁.slice_commute 𝒵₁ (e i) y (𝒵₁.𝒯 A (e i)) (𝒵₁.𝒯 A x)).eq
    _ = _ := by simpa only [𝒵₁.slice_tensor, dualSlice, scaleEnd,
      ContinuousLinearMap.one_def] using H

/-- The right inverse identity for the same coefficients. -/
theorem slice_inverse_right (e : I → 𝒵₁.evolution.stateSpace A) (he : 𝒵₁.TensorSumInPreparedSubspace A e)
    (x y : 𝒵₁.evolution.stateSpace A) (hx : ∑ i, inner ℂ (e i) x • e i = x) :
    ∑ i, 𝒵₁.dualSlice x (e i) * 𝒵₁.slice 𝒵₁ y (e i) =
      inner ℂ x y • (1 : 𝒵₁.EndNat 𝒵₁) := by
  have H := 𝒵₁.slice_prepared_right
    (𝒵₁.gradedTensor.pure A (kets.bar A) y (𝒵₁.𝒯 A x))
    (∑ i, 𝒵₁.gradedTensor.pure A (kets.bar A) (e i) (𝒵₁.𝒯 A (e i))) he
  rw [← inner_conj_symm (∑ i, 𝒵₁.gradedTensor.pure A (kets.bar A) (e i) (𝒵₁.𝒯 A (e i)))
      (𝒵₁.gradedTensor.pure A (kets.bar A) y (𝒵₁.𝒯 A x)),
    𝒵₁.inner_tensorSum, hx, inner_conj_symm, 𝒵₁.slice_sum_right] at H
  simpa only [𝒵₁.slice_tensor, dualSlice, scaleEnd, ContinuousLinearMap.one_def] using H

end Wormholes.TracePairingData.Realization

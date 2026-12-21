module

public import Wormholes.SliceDetection

/-!
# Cross slices with prepared vectors

If either input of an endomorphism slice is prepared, the slice is scalar.
For the second input this uses dagger naturality: the adjoint of a bounded
natural endomorphism is again natural, so it also acts by its scalar at ∅
on prepared states.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 800000

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction) {A : Obj}

local instance preparedSliceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance preparedSliceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance preparedSliceModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)
local instance preparedSliceMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

private def preparedAdjoint (T : 𝒵₁.NatSpace 𝒵₁) : 𝒵₁.NatSpace 𝒵₁ := by
  refine ⟨⟨fun B => (T.val B).adjoint, ?_⟩, ?_⟩
  · apply memℓp_infty
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp T.val.property
    refine ⟨C, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact (ContinuousLinearMap.adjoint.norm_map (T.val B)).le.trans (hC ⟨B, rfl⟩)
  · intro B C f x
    apply ext_inner_left ℂ
    intro y
    calc
      _ = inner ℂ (T.val C y) (𝒵₁.evolution.op f x) :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = inner ℂ (𝒵₁.evolution.op (bordisms.dag f) (T.val C y)) x := by
        rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ (T.val B (𝒵₁.evolution.op (bordisms.dag f) y)) x := by
        rw [T.property C B (bordisms.dag f) y]
      _ = inner ℂ (𝒵₁.evolution.op (bordisms.dag f) y) ((T.val B).adjoint x) :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = inner ℂ y (𝒵₁.evolution.op f ((T.val B).adjoint x)) := by
        rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]

private theorem preparedAdjoint_coefficientAtEmpty (T : 𝒵₁.NatSpace 𝒵₁) :
    𝒵₁.coefficientAtEmpty 𝒵₁ (𝒵₁.preparedAdjoint T) = star (𝒵₁.coefficientAtEmpty 𝒵₁ T) := by
  change inner ℂ 𝒵₁.evolution.one ((T.val spatial.empty).adjoint 𝒵₁.evolution.one) = _
  rw [ContinuousLinearMap.adjoint_inner_right, 𝒵₁.nat_empty, inner_smul_left,
    inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one]
  simp

private theorem inner_nat_prepared_right (T : 𝒵₁.NatSpace 𝒵₁)
    (x y : 𝒵₁.evolution.stateSpace A) (hy : y ∈ preparedSubspace (𝒵₁.evolution.prepare A)) :
    inner ℂ y (T.val A x) = 𝒵₁.coefficientAtEmpty 𝒵₁ T * inner ℂ y x := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ ((𝒵₁.preparedAdjoint T).val A y) x = _
  rw [𝒵₁.nat_prepared _ y hy, inner_smul_left, 𝒵₁.preparedAdjoint_coefficientAtEmpty]
  simp

/-- A prepared first input makes a cross slice scalar. -/
theorem slice_prepared_left (x y : 𝒵₁.evolution.stateSpace A)
    (hx : x ∈ preparedSubspace (𝒵₁.evolution.prepare A)) :
    𝒵₁.slice 𝒵₁ x y = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ y x) := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₁
  intro B z w
  change inner ℂ w ((𝒵₁.slice 𝒵₁ x y T).val B z) = inner ℂ w ((inner ℂ y x) • T.val B z)
  have e : 𝒵₁.slice 𝒵₁ z w (𝒵₁.slice 𝒵₁ x y T) = 𝒵₁.slice 𝒵₁ x y (𝒵₁.slice 𝒵₁ z w T) :=
    DFunLike.congr_fun (𝒵₁.slice_commute 𝒵₁ z w x y).eq T
  rw [← 𝒵₁.coefficientAtEmpty_slice, e, 𝒵₁.coefficientAtEmpty_slice, 𝒵₁.nat_prepared _ x hx, inner_smul_right,
    𝒵₁.coefficientAtEmpty_slice, inner_smul_right, mul_comm]

/-- A prepared second input also makes a cross slice scalar. -/
theorem slice_prepared_right (x y : 𝒵₁.evolution.stateSpace A)
    (hy : y ∈ preparedSubspace (𝒵₁.evolution.prepare A)) :
    𝒵₁.slice 𝒵₁ x y = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ y x) := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₁
  intro B z w
  change inner ℂ w ((𝒵₁.slice 𝒵₁ x y T).val B z) = inner ℂ w ((inner ℂ y x) • T.val B z)
  have e : 𝒵₁.slice 𝒵₁ z w (𝒵₁.slice 𝒵₁ x y T) = 𝒵₁.slice 𝒵₁ x y (𝒵₁.slice 𝒵₁ z w T) :=
    DFunLike.congr_fun (𝒵₁.slice_commute 𝒵₁ z w x y).eq T
  rw [← 𝒵₁.coefficientAtEmpty_slice, e, 𝒵₁.coefficientAtEmpty_slice, 𝒵₁.inner_nat_prepared_right _ x y hy,
    𝒵₁.coefficientAtEmpty_slice, inner_smul_right, mul_comm]

end Realization
end Wormholes.TracePairingData

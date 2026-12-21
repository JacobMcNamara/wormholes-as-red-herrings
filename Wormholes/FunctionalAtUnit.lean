module

public import Wormholes.SliceDetection

/-!
# A norm-one functional from evaluation at ∅

Apply L to the orthogonal projector onto the closed span of the
states prepared by bordisms. Evaluate the resulting natural
transformation at ∅. The identification ℋ̃_∅ ≃ ℂ of (4.9)
gives the scalar `momentAtUnit L`.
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

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 800000

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B C : Obj}


/-- Resolve the normed instances with independent source and target
universes, also when the two realizations happen to coincide. -/
local instance mmtSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance mmtSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

local instance mmtModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance mmtMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

local instance mmtNorm : Norm (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance mmtEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance mmtEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (mmtEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance mmtEndRing : Ring (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance mmtEndNorm : Norm (𝒵₁.EndNat 𝒵₂) := by infer_instance

local instance mmtEndTop : TopologicalSpace (𝒵₁.EndNat 𝒵₂) := by infer_instance

local instance mmtEndNSp : NormedSpace ℂ (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance mmtEndMod : Module ℂ (𝒵₁.EndNat 𝒵₂) := (mmtEndNSp 𝒵₁ 𝒵₂).toModule
local instance mmtEndAct : MulAction ℂ (𝒵₁.EndNat 𝒵₂) :=
  (mmtEndMod 𝒵₁ 𝒵₂).toDistribMulAction.toMulAction

theorem momentAtUnit_norm_le (L : 𝒵₁.EndNat 𝒵₁) : ‖𝒵₁.momentAtUnit L‖ ≤ ‖L‖ := by
  let T := L 𝒵₁.preparedProjector
  calc
    _ ≤ ‖𝒵₁.evolution.one‖ * ‖T.val spatial.empty 𝒵₁.evolution.one‖ := norm_inner_le_norm _ _
    _ ≤ ‖𝒵₁.evolution.one‖ * (‖T.val spatial.empty‖ * ‖𝒵₁.evolution.one‖) :=
      mul_le_mul_of_nonneg_left ((T.val spatial.empty).le_opNorm _) (norm_nonneg _)
    _ = ‖T.val spatial.empty‖ := by rw [𝒵₁.evolution.norm_one, mul_one, one_mul]
    _ ≤ ‖T‖ := 𝒵₁.nat_norm_apply_le 𝒵₁ T _
    _ ≤ ‖L‖ * ‖𝒵₁.preparedProjector‖ := L.le_opNorm _
    _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg _) 𝒵₁.preparedProjector_norm_le_one

theorem momentAtUnit_one : 𝒵₁.momentAtUnit 1 = 1 := by
  change inner ℂ 𝒵₁.evolution.one (𝒵₁.preparedProjector.val spatial.empty 𝒵₁.evolution.one) = 1
  rw [𝒵₁.preparedProjector_one, inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one]
  simp

def functionalAtUnit : 𝒵₁.EndNat 𝒵₁ →L[ℂ] ℂ := by
  let f : 𝒵₁.EndNat 𝒵₁ →ₗ[ℂ] ℂ := {
    toFun := 𝒵₁.momentAtUnit
    map_add' := by
      intro L K
      change inner ℂ 𝒵₁.evolution.one ((L 𝒵₁.preparedProjector).val spatial.empty 𝒵₁.evolution.one +
        (K 𝒵₁.preparedProjector).val spatial.empty 𝒵₁.evolution.one) = _
      exact inner_add_right _ _ _
    map_smul' := by
      intro c L
      change inner ℂ 𝒵₁.evolution.one (c • (L 𝒵₁.preparedProjector).val spatial.empty 𝒵₁.evolution.one) = _
      exact inner_smul_right _ _ _ }
  exact f.mkContinuous 1 (fun L => by rw [one_mul]; exact 𝒵₁.momentAtUnit_norm_le L)

theorem functionalAtUnit_apply (L : 𝒵₁.EndNat 𝒵₁) : 𝒵₁.functionalAtUnit L = 𝒵₁.momentAtUnit L :=
  rfl


end Realization
end Wormholes.TracePairingData

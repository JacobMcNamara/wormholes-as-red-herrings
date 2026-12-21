module
public import Wormholes.SliceExchange
public import Wormholes.SliceLinear
public import Wormholes.SliceProduct
public import Wormholes.JointCharacter

/-!
# Joint characters of slice operators

Even and odd pairs contribute commuting slices. Opposite-parity terms
vanish. The Banach character theorem then gives a unital contractive
functional multiplicative on all slices.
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

local instance sliceModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance sliceMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

private theorem cancel_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L T : E →L[ℂ] E) : L + 0 + (0 + T) = L + T := by simp

private theorem commute_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L T U V : E →L[ℂ] E} (hLU : Commute L U) (hLV : Commute L V)
    (hTU : Commute T U) (hTV : Commute T V) : Commute (L+T) (U+V) :=
  (hLU.add_right hLV).add_left (hTU.add_right hTV)

theorem slice_split (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ x y =
      𝒵₁.slice 𝒵₂ ((𝒵₁.gradedTensor.grade A).component false x) ((𝒵₂.gradedTensor.grade A).component false y) +
      𝒵₁.slice 𝒵₂ ((𝒵₁.gradedTensor.grade A).component true x) ((𝒵₂.gradedTensor.grade A).component true y) := by
  conv_lhs => rw [← (𝒵₁.gradedTensor.grade A).components_sum x, ← (𝒵₂.gradedTensor.grade A).components_sum y]
  rw [𝒵₁.slice_add_left, 𝒵₁.slice_add_right, 𝒵₁.slice_add_right,
    𝒵₁.slice_mixed_zero 𝒵₂ ((𝒵₁.gradedTensor.grade A).homogeneous_component false x)
      ((𝒵₂.gradedTensor.grade A).homogeneous_component true y) (by decide),
    𝒵₁.slice_mixed_zero 𝒵₂ ((𝒵₁.gradedTensor.grade A).homogeneous_component true x)
      ((𝒵₂.gradedTensor.grade A).homogeneous_component false y) (by decide)]
  exact cancel_zero _ _

theorem slice_commute_matched {p q : Bool} {x : 𝒵₁.evolution.stateSpace A} {y : 𝒵₂.evolution.stateSpace A}
    {z : 𝒵₁.evolution.stateSpace B} {w : 𝒵₂.evolution.stateSpace B}
    (hx : (𝒵₁.gradedTensor.grade A).Homogeneous p x) (hy : (𝒵₂.gradedTensor.grade A).Homogeneous p y)
    (hz : (𝒵₁.gradedTensor.grade B).Homogeneous q z) (hw : (𝒵₂.gradedTensor.grade B).Homogeneous q w) :
    Commute (𝒵₁.slice 𝒵₂ x y) (𝒵₁.slice 𝒵₂ z w) := by
  have he := 𝒵₁.slice_exchange 𝒵₂ hx hy hz hw
  rw [𝒵₁.slice_tensor, 𝒵₁.slice_tensor] at he
  exact he.symm

theorem slice_commute (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A)
    (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B) :
    Commute (𝒵₁.slice 𝒵₂ x y) (𝒵₁.slice 𝒵₂ z w) := by
  have h (p q : Bool) := 𝒵₁.slice_commute_matched 𝒵₂
    ((𝒵₁.gradedTensor.grade A).homogeneous_component p x) ((𝒵₂.gradedTensor.grade A).homogeneous_component p y)
    ((𝒵₁.gradedTensor.grade B).homogeneous_component q z) ((𝒵₂.gradedTensor.grade B).homogeneous_component q w)
  rw [𝒵₁.slice_split 𝒵₂ x y, 𝒵₁.slice_split 𝒵₂ z w]
  exact commute_four (h false false) (h false true) (h true false) (h true true)

abbrev SliceFunctional := (𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace 𝒵₂) →L[ℂ] ℂ

def SliceSet : Set (𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace 𝒵₂) :=
  {L | ∃ (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A), L = 𝒵₁.slice 𝒵₂ x y}

theorem sliceSet_commute :
    ∀ L ∈ 𝒵₁.SliceSet 𝒵₂, ∀ K ∈ 𝒵₁.SliceSet 𝒵₂, Commute L K := by
  rintro _ ⟨A,x,y,rfl⟩ _ ⟨B,z,w,rfl⟩
  exact 𝒵₁.slice_commute 𝒵₂ x y z w

structure SliceCharacter (χ : 𝒵₁.SliceFunctional 𝒵₂) : Prop where
  unit : χ 1 = 1
  bound : ∀ T, ‖χ T‖ ≤ ‖T‖
  mul : ∀ {A B : Obj} (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A)
    (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B),
    χ (𝒵₁.slice 𝒵₂ x y * 𝒵₁.slice 𝒵₂ z w) = χ (𝒵₁.slice 𝒵₂ x y) * χ (𝒵₁.slice 𝒵₂ z w)

theorem exists_sliceCharacter : ∃ χ, 𝒵₁.SliceCharacter 𝒵₂ χ := by
  obtain ⟨χ, hu, hb, hm⟩ := exists_joint_character (𝒵₁.SliceSet 𝒵₂) (𝒵₁.sliceSet_commute 𝒵₂)
  exact ⟨χ, hu, hb, fun {A B} x y z w => hm _ ⟨A,x,y,rfl⟩ _ ⟨B,z,w,rfl⟩⟩

end Realization
end Wormholes.TracePairingData

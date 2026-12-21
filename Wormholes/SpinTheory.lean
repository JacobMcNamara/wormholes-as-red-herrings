module

public import Wormholes.BoundaryOps

/-!
# The action of θ_B and fermion parity (§3.2, Definition 4.6)

Given a unitary QFT, consider the operator (−1)^F̂_B θ̂_B on ℋ̃_B.
We have yet to prove spin–statistics. Naturality (3.23)–(3.24)
and non-degeneracy (4.8) imply that θ̂ commutes with the bordism
operators in the sense θ̂_B N̂ = N̂ θ̂_A. As every N̂ is even,
(−1)^F̂_B θ̂_B fixes every state prepared by a bordism ∅ ⟶ B.
Such states need not span ℋ̃_B.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace QFTWithBilinearTensorMap

variable {boundaryOps : BoundaryOps.{i} kets} (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)
  {A B : Obj}

/-- The unitary (−1)^F̂_A θ̂_A. The spin–statistics theorem says
this operator is the identity on the entire extended Hilbert space. -/
def parityCompTwist (A : Obj) : 𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A :=
  (𝒵.map (boundaryOps.twist A)).trans (𝒵.gradedTensor.grade A).parity

theorem parityCompTwist_apply (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.parityCompTwist A x = (𝒵.gradedTensor.grade A).parity (𝒵.map (boundaryOps.twist A) x) := rfl

variable (twistLaws : boundaryOps.TwistLaws)
include twistLaws

/-- Apply (3.24) after the incoming cylinder C_A(β), then use
(4.8) to let β ↓ 0 on each vector. -/
theorem twist_op (f : bordisms.Hom A B) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (boundaryOps.twist B) (𝒵.evolution.op f x) = 𝒵.evolution.op f (𝒵.map (boundaryOps.twist A) x) := by
  apply tendsto_nhds_unique
    ((𝒵.map (boundaryOps.twist B)).continuous.continuousAt.tendsto.comp
      ((𝒵.evolution.op f).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x)))
  apply ((𝒵.evolution.op f).continuous.continuousAt.tendsto.comp
    ((𝒵.map (boundaryOps.twist A)).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x))).congr'
  refine Eventually.of_forall fun r => ?_
  simpa only [𝒵.post, 𝒵.evolution.comp, ContinuousLinearMap.comp_apply, Function.comp_apply] using
    congrArg (fun g => 𝒵.evolution.op g x) (twistLaws.natural A B A f (cylinders.cyl A r)).symm

theorem parityCompTwist_pure (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    𝒵.parityCompTwist (disjointUnion.obj A B) (𝒵.gradedTensor.pure A B x y) =
      𝒵.gradedTensor.pure A B (𝒵.parityCompTwist A x) (𝒵.parityCompTwist B y) := by
  rw [parityCompTwist_apply, twistLaws.pair, 𝒵.pair, 𝒵.gradedTensor.even_pure]
  rfl

theorem parityCompTwist_prepared (f : bordisms.Hom spatial.empty A) :
    𝒵.parityCompTwist A (𝒵.evolution.op f 𝒵.evolution.one) = 𝒵.evolution.op f 𝒵.evolution.one := by
  rw [parityCompTwist_apply, 𝒵.twist_op twistLaws, twistLaws.empty, 𝒵.ident, 𝒵.gradedTensor.even_op,
    𝒵.gradedTensor.even_unit]

theorem parityCompTwist_ketBordism (A : Obj) (s : ℝ) :
    𝒵.parityCompTwist (disjointUnion.obj A (kets.bar A)) (kets.cylinderState 𝒵.evolution A s) =
      kets.cylinderState 𝒵.evolution A s :=
  𝒵.parityCompTwist_prepared twistLaws _

theorem inner_ketBordism_parityCompTwist (A : Obj) (s : ℝ) (x : 𝒵.evolution.stateSpace A)
    (b : 𝒵.evolution.stateSpace (kets.bar A)) :
    inner ℂ (kets.cylinderState 𝒵.evolution A s) (𝒵.gradedTensor.pure A (kets.bar A) (𝒵.parityCompTwist A x)
      (𝒵.parityCompTwist (kets.bar A) b)) =
      inner ℂ (kets.cylinderState 𝒵.evolution A s) (𝒵.gradedTensor.pure A (kets.bar A) x b) := by
  have h := (𝒵.parityCompTwist (disjointUnion.obj A (kets.bar A))).inner_map_map
    (kets.cylinderState 𝒵.evolution A s) (𝒵.gradedTensor.pure A (kets.bar A) x b)
  rw [𝒵.parityCompTwist_ketBordism twistLaws, 𝒵.parityCompTwist_pure twistLaws] at h
  exact h

end QFTWithBilinearTensorMap
end Wormholes.TracePairingData

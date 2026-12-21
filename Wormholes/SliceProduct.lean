module

public import Wormholes.SliceOperator
public import Wormholes.AssocAdjoint

/-!
# Iterated matrix coefficients

For a disjoint union, taking a matrix coefficient between two
pure tensors amounts to taking the two matrix coefficients in
succession. At ∅ the coefficient between 1 and 1 gives the identity.
To use the associator and the unit isomorphism, apply them to
cylinders and let the parameters decrease to zero as in (4.8).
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

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)

/-- Slicing a pure tensor is the product of the individual slice operators,
in the order dictated by successive removal of the left tensor factors. -/
theorem slice_tensor {A B : Obj} (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A)
    (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B) :
    𝒵₁.slice 𝒵₂ (𝒵₁.gradedTensor.pure A B x z) (𝒵₂.gradedTensor.pure A B y w) =
      𝒵₁.slice 𝒵₂ z w * 𝒵₁.slice 𝒵₂ x y := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro C a b
  change inner ℂ b ((𝒵₁.slice 𝒵₂ (𝒵₁.gradedTensor.pure A B x z) (𝒵₂.gradedTensor.pure A B y w) T).val C a) =
    inner ℂ b ((𝒵₁.slice 𝒵₂ z w (𝒵₁.slice 𝒵₂ x y T)).val C a)
  rw [𝒵₁.slice_inner, 𝒵₁.slice_inner, 𝒵₁.slice_inner]
  have hmBC := (𝒵₁.gradedTensor.pure B C).continuous₂.continuousAt.tendsto.comp
    ((𝒵₁.evolution.nondegenerate B z).prodMk_nhds (𝒵₁.evolution.nondegenerate C a))
  have hmABC := (𝒵₁.gradedTensor.pure A (disjointUnion.obj B C)).continuous₂.continuousAt.tendsto.comp
    ((𝒵₁.evolution.nondegenerate A x).prodMk_nhds hmBC)
  have hnAB := (𝒵₂.gradedTensor.pure A B).continuous₂.continuousAt.tendsto.comp
    ((𝒵₂.evolution.nondegenerate A y).prodMk_nhds (𝒵₂.evolution.nondegenerate B w))
  have hnABC := (𝒵₂.gradedTensor.pure (disjointUnion.obj A B) C).continuous₂.continuousAt.tendsto.comp
    (hnAB.prodMk_nhds (𝒵₂.evolution.nondegenerate C b))
  apply tendsto_nhds_unique (hnABC.inner tendsto_const_nhds)
  apply (tendsto_const_nhds.inner
    ((T.val (disjointUnion.obj A (disjointUnion.obj B C))).continuous.continuousAt.tendsto.comp hmABC)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have H := 𝒵₁.natural_inner 𝒵₂ T (identities.collars.assoc A B C t)
    (𝒵₁.gradedTensor.pure (disjointUnion.obj A B) C (𝒵₁.gradedTensor.pure A B x z) a)
    (𝒵₂.gradedTensor.pure A (disjointUnion.obj B C) y (𝒵₂.gradedTensor.pure B C w b))
  rw [𝒵₁.associativity A B C t ht, 𝒵₂.assoc_dagger A B C t ht] at H
  exact H

/-- The matrix coefficient between 1 and 1 at ∅ is the identity. -/
theorem slice_unit : 𝒵₁.slice 𝒵₂ 𝒵₁.evolution.one 𝒵₂.evolution.one = 1 := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₂
  intro A x y
  change inner ℂ y ((𝒵₁.slice 𝒵₂ 𝒵₁.evolution.one 𝒵₂.evolution.one T).val A x) = inner ℂ y (T.val A x)
  rw [𝒵₁.slice_inner]
  have hm := (𝒵₁.gradedTensor.pure spatial.empty A 𝒵₁.evolution.one).continuous.continuousAt.tendsto.comp
    (𝒵₁.evolution.nondegenerate A x)
  apply tendsto_nhds_unique (tendsto_const_nhds.inner
    ((T.val (disjointUnion.obj spatial.empty A)).continuous.continuousAt.tendsto.comp hm))
  apply ((𝒵₂.evolution.nondegenerate A y).inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have H := 𝒵₁.natural_inner 𝒵₂ T (identities.collars.reversals.unL A t) x
    (𝒵₂.gradedTensor.pure spatial.empty A 𝒵₂.evolution.one y)
  rw [𝒵₁.unit.left A t ht, 𝒵₂.unL_dagger A t ht] at H
  exact H.symm

end Realization
end Wormholes.TracePairingData

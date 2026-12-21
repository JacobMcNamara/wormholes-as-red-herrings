module
public import Wormholes.PairTwist
public import Wormholes.UnitaryIntertwiners

/-!
# Recovering fermion parity from the operators assigned to bordisms

The two exchanges act on the even state |C_A(r)⟩ by a twist on
one factor, with cylinders on both sides. Use (3.31) in reverse
to obtain a bordism A → A. For r = t/7 its operator is
(−1)^F Ĉ_A(t). By (4.8) its strong limit as t ↓ 0 is (−1)^F.
Hence an intertwiner of all bordism operators is even.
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

namespace AnalyticData
variable (identities : AnalyticData kets)

/-- Apply the inverse of (3.31) to the composite with |C_A(t/7)⟩_Bord.
The choice t/7 accounts for the cylinders in the two exchanges.
The operator formula below is for t > 0. -/
def parityBordism (A : Obj) (t : ℝ) : bordisms.Hom A A :=
  (kets.ketBordism A A).symm
    (bordisms.comp (identities.pairTwist A (t / 7)) (kets.ketBordism A A (cylinders.cyl A (t / 7))))

end AnalyticData

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)

theorem parity_inner (A : Obj) (x y : 𝒵₁.evolution.stateSpace A) :
    inner ℂ ((𝒵₁.gradedTensor.grade A).parity x) y = inner ℂ x ((𝒵₁.gradedTensor.grade A).parity y) := by
  have h := (𝒵₁.gradedTensor.grade A).parity.inner_map_map x ((𝒵₁.gradedTensor.grade A).parity y)
  rw [(𝒵₁.gradedTensor.grade A).involutive] at h
  exact h

theorem inner_pairTwist (A : Obj) (r : ℝ) (hr : 0 < r) (x : 𝒵₁.evolution.stateSpace A)
    (z : 𝒵₁.evolution.stateSpace (kets.bar A)) (w : 𝒵₁.evolution.stateSpace (disjointUnion.obj A (kets.bar A)))
    (hw : (𝒵₁.gradedTensor.grade _).parity w = w) :
    inner ℂ (𝒵₁.gradedTensor.pure _ _ x z) (𝒵₁.evolution.op (identities.pairTwist A r) w) =
    inner ℂ (𝒵₁.gradedTensor.pure _ _ ((𝒵₁.gradedTensor.grade A).parity x) z)
      (𝒵₁.evolution.op (disjointUnion.pair (cylinders.cyl A (r+(r+r))) (cylinders.cyl (kets.bar A)
        (r+(r+r)))) w) := by
  refine 𝒵₁.gradedTensor.ext_on_even_pure
    (L := (innerSL ℂ (𝒵₁.gradedTensor.pure _ _ x z)).comp (𝒵₁.evolution.op (identities.pairTwist A r)))
    (M := (innerSL ℂ (𝒵₁.gradedTensor.pure _ _ ((𝒵₁.gradedTensor.grade A).parity x) z)).comp
      (𝒵₁.evolution.op (disjointUnion.pair (cylinders.cyl A (r+(r+r))) (cylinders.cyl (kets.bar A)
        (r+(r+r)))))) ?_ w hw
  intro p a b ha hb
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, 𝒵₁.op_pairTwist A r hr p a b ha hb,
    𝒵₁.gradedTensor.naturality, inner_smul_right, 𝒵₁.gradedTensor.pure_inner, 𝒵₁.parity_inner A,
      𝒵₁.gradedTensor.even_op]
  cases p <;> simp_all only [Grading.homogeneous_true, Grading.homogeneous_false,
    Bool.false_eq_true, ↓reduceIte, map_neg, inner_neg_right, neg_mul, one_mul]

theorem op_parityBordism (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (identities.parityBordism A t) x = (𝒵₁.gradedTensor.grade A).parity (𝒵₁.evolution.op
      (cylinders.cyl A t) x) := by
  let r := t / 7
  have hr : 0 < r := by unfold r; positivity
  have h3 := add_pos hr (add_pos hr hr)
  apply ext_inner_left ℂ
  intro y
  have h := (𝒵₁.presentation A A).matrix_coeff (identities.parityBordism A t) x y
  change _ = inner ℂ (𝒵₁.gradedTensor.pure _ _ y (𝒵₁.𝒯 A x))
    (𝒵₁.evolution.op (kets.ketBordism A A (identities.parityBordism A t)) 𝒵₁.evolution.one) at h
  rw [h, AnalyticData.parityBordism, Equiv.apply_symm_apply, 𝒵₁.evolution.comp,
    ContinuousLinearMap.comp_apply]
  change inner ℂ (𝒵₁.gradedTensor.pure _ _ y (𝒵₁.𝒯 A x))
    (𝒵₁.evolution.op (identities.pairTwist A r) (kets.cylinderState 𝒵₁.evolution A r)) = _
  rw [𝒵₁.inner_pairTwist A r hr y _ _ (kets.ket_even 𝒵₁.evolution 𝒵₁.gradedTensor A r),
    kets.pair_ketBordism 𝒵₁.evolution A h3 hr,
    show r + ((r+(r+r)) + (r+(r+r))) = t by unfold r; ring, ← 𝒵₁.parity_inner]
  exact ((𝒵₁.presentation A A).matrix_coeff (cylinders.cyl A t) x ((𝒵₁.gradedTensor.grade A).parity y)).symm

theorem parity_strong (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    Tendsto (fun t => 𝒵₁.evolution.op (identities.parityBordism A t) x) (𝓝[>] 0)
      (𝓝 ((𝒵₁.gradedTensor.grade A).parity x)) := by
  apply ((𝒵₁.gradedTensor.grade A).parity.continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate
    A x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (𝒵₁.op_parityBordism A t ht x).symm

variable (𝒵₂ : Realization.{h'} identities partitionFunction)

/-- No tensor compatibility or normalization at ∅ is needed for evenness. -/
theorem intertwiner_even (A : Obj) (L : 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A)
    (h : ∀ (f : bordisms.Hom A A) x, L (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (L x))
      (x : 𝒵₁.evolution.stateSpace A) :
    L ((𝒵₁.gradedTensor.grade A).parity x) = (𝒵₂.gradedTensor.grade A).parity (L x) := by
  apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp (𝒵₁.parity_strong A x))
  apply (𝒵₂.parity_strong A (L x)).congr
  exact fun t => (h (identities.parityBordism A t) x).symm

theorem comparison_even (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    u.app A ((𝒵₁.gradedTensor.grade A).parity x) = (𝒵₂.gradedTensor.grade A).parity (u.app A x) :=
  𝒵₁.intertwiner_even 𝒵₂ A (u.app A).toContinuousLinearEquiv.toContinuousLinearMap
    (u.natural A A) x

end Realization
end Wormholes.TracePairingData

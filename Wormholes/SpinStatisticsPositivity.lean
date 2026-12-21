module

public import Wormholes.SpinContraction

/-!
# Positivity of (−1)^F̂_A θ̂_A

Glue the kets of C_A(s) and C_A(t) using the exchange of the two
copies of A. Non-degeneracy (4.8) lets the auxiliary cylinder parameters
tend to zero. For s = t = β/2 the matrix coefficient

    ⟨x | Ĉ_A(β) (−1)^F̂_A θ̂_A | x⟩

is a squared norm. Apply (4.8) again as β ↓ 0 to prove positivity
on all of ℋ̃_A.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology ComplexOrder

namespace Wormholes.TracePairingData.QFTWithBilinearTensorMap

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction) {identities : AnalyticData kets}
    (hX : boundaryOps.IsomorphismsOnCylinders identities)

include hX

theorem unitLaw : identities.collars.reversals.UnitLaw 𝒵.evolution 𝒵.gradedTensor.toFactorization := by
  constructor
  · intro A r hr x
    rw [hX.unitL A r hr, 𝒵.post, 𝒵.unitL]
  · intro A r hr x
    rw [hX.unitR A r hr, 𝒵.post, 𝒵.unitR]

/-- After the auxiliary cylinder parameter tends to zero, the
matrix coefficient is ⟨x | Ĉ_A(s+t) | y⟩. -/
theorem inner_cylinder_exchange (A : Obj) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A s) x)
      (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A)) (𝒵.gradedTensor.pure _ A (kets.cylinderState
        𝒵.evolution A t) y)) =
    inner ℂ x (𝒵.evolution.op (cylinders.cyl A (s + t)) y) := by
  let q := (𝒵.gradedTensor.pure (disjointUnion.obj A (kets.bar A)) A).flip
  let d := (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A))).toContinuousLinearEquiv.toContinuousLinearMap
  refine inner_cylinder_limit (fun r => 𝒵.evolution.op (cylinders.cyl A r)) ?_ (𝒵.evolution.nondegenerate A)
    q (kets.cylinderState 𝒵.evolution A) (kets.continuous_cylinderState 𝒵.evolution A)
    (fun r => 𝒵.evolution.op (identities.collars.reversals.exchangeCylindersLeft A r)) d ?_
    (identities.collars.reversals.inner_insertLeft 𝒵.evolution 𝒵.gradedTensor.toFactorization
      identities.collars.cylinderContractions (𝒵.unitLaw hX) A)
    s t hs ht x y
  · intro r u hr hu
    rw [cylinders.add A r u hr hu, 𝒵.evolution.comp]
  · intro r u hr hu z
    simp only [q, ContinuousLinearMap.flip_apply]
    rw [hX.exchangeCylindersLeft A r hr, 𝒵.post, 𝒵.gradedTensor.naturality, kets.pair_ketBordism 𝒵.evolution
      A hr hu]
    rfl

variable (tw : boundaryOps.TwistLaws)
include tw

/-- Express ⟨x | Ĉ_A(s+t) (−1)^F̂_A θ̂_A | y⟩ as the inner
product of two contractions of the cylinder kets. -/
theorem inner_cylinder_parityCompTwist (A : Obj) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ x (𝒵.evolution.op (cylinders.cyl A (s + t)) (𝒵.parityCompTwist A y)) =
      inner ℂ (ketJ (𝒵.gradedTensor.pure A (kets.bar A)) (kets.cylinderState 𝒵.evolution A s) y)
        (ketJ (𝒵.gradedTensor.pure A (kets.bar A)) (kets.cylinderState 𝒵.evolution A t) x) := by
  obtain ⟨T, hT⟩ := kets.exists_swap_out 𝒵.gradedTensor A
  let q := (𝒵.gradedTensor.pure (disjointUnion.obj A (kets.bar A)) A).flip
  have hq : ∀ a w b v, inner ℂ (q a w) (q b v) = inner ℂ a b * inner ℂ w v := by
    intro a w b v
    simp only [q, ContinuousLinearMap.flip_apply, 𝒵.gradedTensor.pure_inner, mul_comm]
  rw [← 𝒵.inner_cylinder_exchange hX A s t hs ht x, 𝒵.inner_exchangeOuterLeft tw A T hT]
  exact inner_cross_eq_inner_ketJ (𝒵.gradedTensor.pure A (kets.bar A))
    (fun a b c d => 𝒵.gradedTensor.pure_inner _ _ a c b d) (𝒵.gradedTensor.pure_dense _ _) q hq T hT
    x y (kets.cylinderState 𝒵.evolution A s) (kets.cylinderState 𝒵.evolution A t)

/-- The composite of parity and geometric twist is positive. -/
theorem parityCompTwist_positive (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    0 ≤ inner ℂ x (𝒵.parityCompTwist A x) := by
  have h := (tendsto_const_nhds (x := x) (f := 𝓝[>] (0 : ℝ))).inner
    (𝕜 := ℂ) (𝒵.evolution.nondegenerate A (𝒵.parityCompTwist A x))
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 ≤ inner ℂ x (𝒵.evolution.op (cylinders.cyl A r) (𝒵.parityCompTwist A x))
  have he := 𝒵.inner_cylinder_parityCompTwist hX tw A (r / 2) (r / 2) (half_pos hr) (half_pos hr) x x
  rw [add_halves] at he
  rw [he, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

end Wormholes.TracePairingData.QFTWithBilinearTensorMap

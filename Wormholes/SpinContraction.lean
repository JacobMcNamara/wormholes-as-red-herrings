module

public import Wormholes.SpinTheory

/-!
# Exchanging the two copies of A in (A ⊔ B) ⊔ A

On (a ⊗ b) ⊗ x with a and b of equal parity, the symmetry of
super-Hilbert spaces and the twist of B act on b by (−1)^F̂_B θ̂_B.
Now take B = Ā. In the matrix coefficient between two states
prepared by cylinder kets, the same operator on the external A
cancels this factor. This uses naturality on the ket bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.QFTWithBilinearTensorMap

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)

theorem map_twistedSwap {A B : Obj} {p : Bool} {a : 𝒵.evolution.stateSpace A} {b : 𝒵.evolution.stateSpace B}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade B).Homogeneous p b) :
    𝒵.map (boundaryOps.twistedSwap A B) (𝒵.gradedTensor.pure A B a b) =
      𝒵.gradedTensor.pure B A (𝒵.parityCompTwist B b) a := by
  have hb' : (𝒵.gradedTensor.grade B).Homogeneous p (𝒵.map (boundaryOps.twist B) b) := by
    unfold Grading.Homogeneous at *
    rw [𝒵.even_map, hb]
    cases p <;> simp
  rw [BoundaryOps.twistedSwap, 𝒵.comp, 𝒵.pair, 𝒵.ident, 𝒵.swap A B p p _ _ ha hb',
    𝒵.parityCompTwist_apply, show (𝒵.gradedTensor.grade B).parity (𝒵.map (boundaryOps.twist B) b) = _ from hb']
  cases p <;> simp

private theorem map_swap_even_left {A B : Obj} {a : 𝒵.evolution.stateSpace A}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous false a) (b : 𝒵.evolution.stateSpace B) :
    𝒵.map (boundaryOps.swap A B) (𝒵.gradedTensor.pure A B a b) = 𝒵.gradedTensor.pure B A b a := by
  conv_lhs => rw [← (𝒵.gradedTensor.grade B).components_sum b]
  rw [map_add, map_add,
    𝒵.swap A B false false _ _ ha ((𝒵.gradedTensor.grade B).homogeneous_component false b),
    𝒵.swap A B false true _ _ ha ((𝒵.gradedTensor.grade B).homogeneous_component true b)]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [← add_apply, ← map_add, (𝒵.gradedTensor.grade B).components_sum]

theorem map_exchangeOuterLeft {A B : Obj} {p : Bool} {a : 𝒵.evolution.stateSpace A}
    {b : 𝒵.evolution.stateSpace B}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade B).Homogeneous p b)
    (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (boundaryOps.exchangeOuterLeft A B) (𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A B a b) x) =
      𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A B x (𝒵.parityCompTwist B b)) a := by
  have hab : (𝒵.gradedTensor.grade (disjointUnion.obj A B)).Homogeneous false (𝒵.gradedTensor.pure A B a b) := by
    simpa only [Bool.xor_self] using 𝒵.gradedTensor.homogeneous_pure ha hb
  rw [BoundaryOps.exchangeOuterLeft, 𝒵.comp, 𝒵.comp, 𝒵.map_swap_even_left hab,
    𝒵.pair, 𝒵.ident, 𝒵.map_twistedSwap ha hb, 𝒵.reassoc]

/-- Act on y by (−1)^F̂_A θ̂_A. The resulting matrix coefficient
is the one for the ordinary exchange of the two outer factors. -/
theorem inner_exchangeOuterLeft (twistLaws : boundaryOps.TwistLaws) (A : Obj)
    (T : 𝒵.evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) →L[ℂ]
      𝒵.evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A))
    (hT : ∀ x a b, T (𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A (kets.bar A) a b) x) =
      𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A (kets.bar A) x b) a)
    (s r : ℝ) (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A s) x)
      (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A)) (𝒵.gradedTensor.pure _ A (kets.cylinderState
        𝒵.evolution A r) (𝒵.parityCompTwist A y))) =
    inner ℂ (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A s) x)
      (T (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A r) y)) := by
  let q := (𝒵.gradedTensor.pure (disjointUnion.obj A (kets.bar A)) A).flip
  let d := (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A))).toContinuousLinearEquiv.toContinuousLinearMap
  let l := innerSL ℂ (q x (kets.cylinderState 𝒵.evolution A s))
  refine 𝒵.gradedTensor.ext_on_even_pure
    (L := l.comp (d.comp (q (𝒵.parityCompTwist A y)))) (M := l.comp (T.comp (q y)))
    ?_ _ (kets.ket_even 𝒵.evolution 𝒵.gradedTensor A r)
  intro p a b ha hb
  change inner ℂ (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A s) x)
      (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A))
        (𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A (kets.bar A) a b) (𝒵.parityCompTwist A y))) =
    inner ℂ (𝒵.gradedTensor.pure _ A (kets.cylinderState 𝒵.evolution A s) x)
      (T (𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A (kets.bar A) a b) y))
  rw [𝒵.map_exchangeOuterLeft ha hb, hT, 𝒵.gradedTensor.pure_inner, 𝒵.gradedTensor.pure_inner,
    𝒵.inner_ketBordism_parityCompTwist twistLaws]

end Wormholes.TracePairingData.QFTWithBilinearTensorMap

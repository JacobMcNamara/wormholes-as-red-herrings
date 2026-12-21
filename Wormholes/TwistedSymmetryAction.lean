module

public import Wormholes.BoundaryOps

/-!
# The Koszul sign and the action of θ_B

For two homogeneous vectors of the same parity, twisting the second
factor cancels the sign in the symmetry of super-Hilbert spaces.
Their tensor is even, so exchanging this pair with a third vector
contributes no sign.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}

namespace QFTWithSpinStatistics

variable (𝒵 : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)

/-- Twisting one factor cancels the exchange sign for equal parities. -/
theorem map_twistedSwap {A B : Obj} {p : Bool} {a : 𝒵.evolution.stateSpace A} {b : 𝒵.evolution.stateSpace B}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade B).Homogeneous p b) :
    𝒵.map (boundaryOps.twistedSwap A B) (𝒵.gradedTensor.pure A B a b) = 𝒵.gradedTensor.pure B A b a := by
  rw [BoundaryOps.twistedSwap, 𝒵.comp, 𝒵.pair, 𝒵.ident, 𝒵.twist]
  cases p
  · rw [show (𝒵.gradedTensor.grade B).parity b = b from hb, 𝒵.swap A B false false a b ha hb]
    simp
  · rw [show (𝒵.gradedTensor.grade B).parity b = -b from hb, map_neg, map_neg,
      𝒵.swap A B true true a b ha hb]
    simp

/-- An even left factor passes any right factor without a sign. -/
theorem map_swap_even_left {A B : Obj} {a : 𝒵.evolution.stateSpace A}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous false a) (b : 𝒵.evolution.stateSpace B) :
    𝒵.map (boundaryOps.swap A B) (𝒵.gradedTensor.pure A B a b) = 𝒵.gradedTensor.pure B A b a := by
  conv_lhs => rw [← (𝒵.gradedTensor.grade B).components_sum b]
  rw [map_add, map_add,
    𝒵.swap A B false false _ _ ha ((𝒵.gradedTensor.grade B).homogeneous_component false b),
    𝒵.swap A B false true _ _ ha ((𝒵.gradedTensor.grade B).homogeneous_component true b)]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [← add_apply, ← map_add, (𝒵.gradedTensor.grade B).components_sum]

/-- An even right factor passes any left factor without a sign. -/
theorem map_swap_even_right {A B : Obj} (a : 𝒵.evolution.stateSpace A) {b : 𝒵.evolution.stateSpace B}
    (hb : (𝒵.gradedTensor.grade B).Homogeneous false b) :
    𝒵.map (boundaryOps.swap A B) (𝒵.gradedTensor.pure A B a b) = 𝒵.gradedTensor.pure B A b a := by
  conv_lhs => rw [← (𝒵.gradedTensor.grade A).components_sum a]
  rw [map_add, add_apply, map_add,
    𝒵.swap A B false false _ _ ((𝒵.gradedTensor.grade A).homogeneous_component false a) hb,
    𝒵.swap A B true false _ _ ((𝒵.gradedTensor.grade A).homogeneous_component true a) hb]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [← map_add, (𝒵.gradedTensor.grade A).components_sum]

/-- For (a ⊗ b) ⊗ x with a and b of equal parity, θ_B on b cancels
the Koszul sign. The image is (x ⊗ b) ⊗ a. -/
theorem map_exchangeOuterLeft {A B : Obj} {p : Bool} {a : 𝒵.evolution.stateSpace A}
    {b : 𝒵.evolution.stateSpace B}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade B).Homogeneous p b)
    (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (boundaryOps.exchangeOuterLeft A B) (𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A B a b) x) =
      𝒵.gradedTensor.pure _ A (𝒵.gradedTensor.pure A B x b) a := by
  have hab : (𝒵.gradedTensor.grade (disjointUnion.obj A B)).Homogeneous false (𝒵.gradedTensor.pure A B a b) := by
    simpa only [Bool.xor_self] using 𝒵.gradedTensor.homogeneous_pure ha hb
  rw [BoundaryOps.exchangeOuterLeft, 𝒵.comp, 𝒵.comp, 𝒵.map_swap_even_left hab,
    𝒵.pair, 𝒵.ident, 𝒵.map_twistedSwap ha hb, 𝒵.reassoc]

/-- For x ⊗ (a ⊗ b) with a and b of equal parity, θ_B on b cancels
the Koszul sign. The image is b ⊗ (a ⊗ x). -/
theorem map_exchangeOuterRight {A B : Obj} {p : Bool} {a : 𝒵.evolution.stateSpace A}
    {b : 𝒵.evolution.stateSpace B}
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade B).Homogeneous p b)
    (x : 𝒵.evolution.stateSpace B) :
    𝒵.map (boundaryOps.exchangeOuterRight A B) (𝒵.gradedTensor.pure B _ x (𝒵.gradedTensor.pure A B a b)) =
      𝒵.gradedTensor.pure B _ b (𝒵.gradedTensor.pure A B a x) := by
  have hab : (𝒵.gradedTensor.grade (disjointUnion.obj A B)).Homogeneous false (𝒵.gradedTensor.pure A B a b) := by
    simpa only [Bool.xor_self] using 𝒵.gradedTensor.homogeneous_pure ha hb
  rw [BoundaryOps.exchangeOuterRight, 𝒵.comp, 𝒵.comp, 𝒵.map_swap_even_right x hab,
    𝒵.pair, 𝒵.map_twistedSwap ha hb, 𝒵.ident, 𝒵.assoc]

end QFTWithSpinStatistics
end Wormholes.TracePairingData

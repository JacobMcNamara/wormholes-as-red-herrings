module

public import Wormholes.SymmetryGroup
public import Wormholes.HomRealization
public import Wormholes.InvariantIntertwiner

/-!
# Symmetries and the inclusion ℋ_B → ℋ̃_B

A unitary symmetry intertwines the Euclidean evolution operators N̂ and
fixes 1 ∈ ℂ at ∅. In §9 it also preserves fermion parity and the tensor
products (4.9). We first consider arbitrary families of additional operators
and tensor products, then specialize to these in `GradedFactorization`.

Compactness of Ĉ_B(β) for β > 0 and non-degeneracy (4.8) imply compactness
of the group. All states M̂(1) are invariant. For the reverse inclusion in
Theorem 1.1(c), it suffices to prove fullness on intertwiners from ℋ̃_∅,
as done in `Realization.unitFull`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e a t

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)

/-- Operators and tensor products a symmetry must preserve in addition to
1 ∈ ℂ at ∅ and the N̂. For the QFT, `extraOp` gives (−1)^F and `tensor`
is the pure tensor map of (4.9). -/
structure SymmetryConstraints where
  ExtraOperatorIndex : Obj → Obj → Type a
  extraOp : ∀ {A B}, ExtraOperatorIndex A B → evolution.stateSpace A →L[ℂ] evolution.stateSpace B
  Tensor : Type t
  left : Tensor → Obj
  right : Tensor → Obj
  output : Tensor → Obj
  tensor : ∀ j, evolution.stateSpace (left j) × evolution.stateSpace (right j) → evolution.stateSpace (output j)
  continuous_tensor : ∀ j, Continuous (tensor j)

variable (C : evolution.SymmetryConstraints)

/-- The operators to be intertwined are the N̂ together with the `extraOp`. -/
def symmetrySystem : Wormholes.SymmetrySystem Obj evolution.stateSpace where
  unitObject := spatial.empty
  unitVector := evolution.one
  OperatorIndex A B := bordisms.Hom A B ⊕ C.ExtraOperatorIndex A B
  op := fun T => match T with
    | Sum.inl f => evolution.op f
    | Sum.inr T => C.extraOp T
  Tensor := C.Tensor
  left := C.left
  right := C.right
  output := C.output
  tensor := C.tensor
  continuous_tensor := C.continuous_tensor

/-- The group of unitary families fixing 1, intertwining the N̂ and the
specified additional operators, and preserving the tensor products. -/
abbrev SymmetryGroup := (evolution.symmetrySystem C).Aut

/-- The symmetry action written as bounded linear operators. -/
def symmetryAction (B : Obj) : evolution.SymmetryGroup C → evolution.stateSpace B →L[ℂ] evolution.stateSpace B :=
  fun g => ((evolution.symmetrySystem C).operator g B).toLinearIsometry.toContinuousLinearMap

/-- Every symmetry fixes 1 ∈ ℂ under ℋ̃_∅ ≃ ℂ. -/
theorem symmetry_fixes_one (g : evolution.SymmetryGroup C) :
    evolution.symmetryAction C spatial.empty g evolution.one = evolution.one :=
  ((evolution.symmetrySystem C).operator_compatible g).1

/-- Each Euclidean evolution operator N̂ intertwines the symmetry actions. -/
theorem symmetry_intertwines_op {A B : Obj}
    (g : evolution.SymmetryGroup C) (f : bordisms.Hom A B) (x : evolution.stateSpace A) :
    evolution.symmetryAction C B g (evolution.op f x) = evolution.op f (evolution.symmetryAction C A g x) :=
  ((evolution.symmetrySystem C).operator_compatible g).2.1 A B (Sum.inl f) x

/-- The additional operators, in particular fermion parity for a QFT, intertwine the actions. -/
theorem symmetry_intertwines_extra {A B : Obj}
    (g : evolution.SymmetryGroup C) (T : C.ExtraOperatorIndex A B) (x : evolution.stateSpace A) :
    evolution.symmetryAction C B g (C.extraOp T x) = C.extraOp T (evolution.symmetryAction C A g x) :=
  ((evolution.symmetrySystem C).operator_compatible g).2.1 A B (Sum.inr T) x

/-- The full group preserves every specified tensor map. -/
theorem symmetry_preserves_tensor (g : evolution.SymmetryGroup C) (j : C.Tensor)
    (x : evolution.stateSpace (C.left j)) (y : evolution.stateSpace (C.right j)) :
    evolution.symmetryAction C (C.output j) g (C.tensor j (x, y)) =
      C.tensor j (evolution.symmetryAction C (C.left j) g x, evolution.symmetryAction C (C.right j) g y) :=
  ((evolution.symmetrySystem C).operator_compatible g).2.2 j x y

/-- The ket identities imply that every N̂ is compact. -/
theorem op_compact_of_homKetData
    (K : ∀ A B, HomKetData.{h,hb,e} evolution A B)
    {A B : Obj} (f : bordisms.Hom A B) : IsCompactOperator (evolution.op f) := by
  have hc := (K A B).action_compact (bordisms.ket partitionFunction f)
  simpa only [HomKetData.action_ket] using hc

/-- The constructed full symmetry group is compact. Hausdorffness and the
topological-group laws are inherited from `SymmetrySystem.Aut`. No maximality
or compactness assumption about the group is introduced. -/
theorem symmetryGroup_compactSpace
    (K : ∀ A B, HomKetData.{h,hb,e} evolution A B) : CompactSpace (evolution.SymmetryGroup C) := by
  apply (evolution.symmetrySystem C).compactSpace_of_strong_compact_arrows
    (fun A (s : ℝ) => Sum.inl (cylinders.cyl A s)) (fun _ => 𝓝[>] (0 : ℝ))
  · intro A s
    exact evolution.op_compact_of_homKetData K (cylinders.cyl A s)
  · exact evolution.nondegenerate

/-- Prepared states are fixed because evolution intertwines and 1 at ∅ is
fixed. This does not require the prepared states to span the full state space. -/
theorem symmetry_fixes_prepare (g : evolution.SymmetryGroup C)
    (B : Obj) (M : reflection.Filling B) :
    evolution.symmetryAction C B g (evolution.prepare B M) = evolution.prepare B M := by
  unfold prepare
  rw [evolution.symmetry_intertwines_op, evolution.symmetry_fixes_one]

/-- The image of ℋ_B in ℋ̃_B consists of invariant states. -/
theorem preparedSubspace_le_symmetryFixed (B : Obj) :
    preparedSubspace (evolution.prepare B) ≤ fixedSubspace (evolution.symmetryAction C B) :=
  preparedSubspace_le_fixedSubspace (evolution.symmetryAction C B) (evolution.prepare B)
    (fun g M => evolution.symmetry_fixes_prepare C g B M)

/-- The image of ℋ_B equals the invariant subspace exactly when every
intertwiner ℂ → ℋ̃_B factors through the inclusion ℋ_B → ℋ̃_B. -/
theorem prepared_eq_symmetryFixed_iff_fullness (B : Obj) :
    preparedSubspace (evolution.prepare B) = fixedSubspace (evolution.symmetryAction C B) ↔
      FullOnInvariantScalars (evolution.symmetryAction C B) (evolution.inclusion B).toContinuousLinearMap :=
  preparedSubspace_eq_fixedSubspace_iff_fullness (evolution.symmetryAction C B)
    (partitionFunction.kernel B) (evolution.prepare B) (evolution.prepare_gram B)
    (fun g M => evolution.symmetry_fixes_prepare C g B M)

end Wormholes.TracePairingData.EuclideanEvolution

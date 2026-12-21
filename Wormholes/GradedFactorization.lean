module

public import Wormholes.TensorRepresentation
public import Wormholes.Grading
public import Wormholes.EuclideanEvolutionSymmetry

/-!
# Grading and the symmetry group G

We require 1 at ∅, each Euclidean evolution operator N̂ and each pure
tensor map of (4.9) to be even. The group G consists of families of
even unitaries fixing 1, intertwining the N̂ and preserving pure tensors.
Fermion parity (−1)^F is a central element of G with square 1.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}

/-- A supplied factorization in which 1 ∈ ℋ̃_∅, the bordism operators and the tensor maps are even. -/
structure GradedFactorization (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (disjointUnion : bordisms.TensorData)
    extends Factorization evolution disjointUnion where
  grade : ∀ A, Grading (evolution.stateSpace A)
  even_unit : (grade spatial.empty).parity evolution.one = evolution.one
  even_op : ∀ {A B} (f : bordisms.Hom A B) (x : evolution.stateSpace A),
    (grade B).parity (evolution.op f x) = evolution.op f ((grade A).parity x)
  even_pure : ∀ A B (x : evolution.stateSpace A) (y : evolution.stateSpace B),
    (grade (disjointUnion.obj A B)).parity (pure A B x y) =
      pure A B ((grade A).parity x) ((grade B).parity y)

namespace GradedFactorization

variable {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {disjointUnion :
  bordisms.TensorData}
  (V : GradedFactorization evolution disjointUnion)

/-- Exactly one parity arrow at each object. Equality transports its target;
there is no extra arrow between distinct objects. -/
def constraints : evolution.SymmetryConstraints where
  ExtraOperatorIndex A B := PLift (A = B)
  extraOp := fun {A B} e => by
    cases e.down
    exact (V.grade A).parity.toContinuousLinearEquiv.toContinuousLinearMap
  Tensor := Obj × Obj
  left := Prod.fst
  right := Prod.snd
  output := fun j => disjointUnion.obj j.1 j.2
  tensor := fun j p => V.pure j.1 j.2 p.1 p.2
  continuous_tensor := fun _ => by fun_prop

/-- The full unitary families satisfying these constraints are exactly those
fixing 1 ∈ ℂ and preserving evolution, parity, and pure tensors. -/
theorem compatible_iff (W : ∀ A, evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace A) :
    (evolution.symmetrySystem V.constraints).Compatible W ↔
      W spatial.empty evolution.one = evolution.one ∧
      (∀ A B (f : bordisms.Hom A B) (x : evolution.stateSpace A),
        W B (evolution.op f x) = evolution.op f (W A x)) ∧
      (∀ A (x : evolution.stateSpace A),
        W A ((V.grade A).parity x) = (V.grade A).parity (W A x)) ∧
      (∀ A B (x : evolution.stateSpace A) (y : evolution.stateSpace B),
        W (disjointUnion.obj A B) (V.pure A B x y) = V.pure A B (W A x) (W B y)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_, ?_⟩
    · intro A B f x
      exact h.2.1 A B (Sum.inl f) x
    · intro A x
      exact h.2.1 A A (Sum.inr ⟨rfl⟩) x
    · intro A B x y
      exact h.2.2 (A, B) x y
  · rintro ⟨hv, hop, hp, ht⟩
    refine ⟨hv, ?_, ?_⟩
    · intro A B f x
      cases f with
      | inl f => exact hop A B f x
      | inr e =>
        cases e with
        | up e =>
          cases e
          exact hp A x
    · intro j x y
      exact ht j.1 j.2 x y

/-- The specified parity family belongs to the full symmetry group. -/
def paritySymmetry : evolution.SymmetryGroup V.constraints :=
  ⟨fun A => (V.grade A).parity, (V.compatible_iff _).mpr
    ⟨V.even_unit, fun _ _ f x => V.even_op f x,
      fun _ _ => rfl, V.even_pure⟩⟩

@[simp]
theorem paritySymmetry_apply (A : Obj) (x : evolution.stateSpace A) :
    (evolution.symmetrySystem V.constraints).operator V.paritySymmetry A x =
      (V.grade A).parity x := rfl

/-- Parity has order dividing two; a purely even realization is allowed. -/
@[simp]
theorem paritySymmetry_mul_self : V.paritySymmetry * V.paritySymmetry = 1 := by
  apply Subtype.ext
  funext A
  apply LinearIsometryEquiv.ext
  intro x
  exact (V.grade A).involutive x

@[simp]
theorem paritySymmetry_sq : V.paritySymmetry ^ 2 = 1 := by
  rw [pow_two, V.paritySymmetry_mul_self]

/-- Every member of the full symmetry group commutes with parity. -/
theorem paritySymmetry_central (g : evolution.SymmetryGroup V.constraints) :
    V.paritySymmetry * g = g * V.paritySymmetry := by
  apply Subtype.ext
  funext A
  apply LinearIsometryEquiv.ext
  intro x
  exact ((V.compatible_iff _).mp
    ((evolution.symmetrySystem V.constraints).operator_compatible g)).2.2.1 A x |>.symm

end GradedFactorization
end Wormholes.TracePairingData.EuclideanEvolution

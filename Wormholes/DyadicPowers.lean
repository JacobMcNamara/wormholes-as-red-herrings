module
public import Wormholes.Projectors
public import Wormholes.DaggerProduct

/-!
# Repeated squaring in a Hilbert space of endomorphisms

The square of a self-adjoint arrow of regular operator norm one is again
self-adjoint of regular operator norm one. Thus the powers cannot tend to
zero in the Hilbert space norm. No identity in the Hilbert algebra is used.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)


def squareIterate (a : bordisms.HSHom partitionFunction A A) : ℕ → bordisms.HSHom partitionFunction A A
  | 0 => a
  | n+1 => compose partitionFunction traceFolds A A A (squareIterate a n) (squareIterate a n)

theorem iterate_product (a : bordisms.HSHom partitionFunction A A) (m n : ℕ) :
    compose partitionFunction traceFolds A A A ((compose partitionFunction traceFolds A A A a)^[m] a)
      ((compose partitionFunction traceFolds A A A a)^[n] a) =
      (compose partitionFunction traceFolds A A A a)^[m+n+1] a := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, zero_add, Function.iterate_succ_apply']
  | succ m ih =>
    rw [Function.iterate_succ_apply', compose_assoc, ih, Nat.succ_add]
    exact (Function.iterate_succ_apply' _ (m+n+1) _).symm

theorem squareIterate_eq (a : bordisms.HSHom partitionFunction A A) (n : ℕ) :
    squareIterate partitionFunction traceFolds a n = (compose partitionFunction traceFolds A A A a)^[2^n -
      1] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squareIterate, ih, iterate_product, pow_succ]
    congr 2
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega

theorem squareIterate_self {a : bordisms.HSHom partitionFunction A A}
    (ha : bordisms.dagger partitionFunction a = a) (n : ℕ) :
    bordisms.dagger partitionFunction (squareIterate partitionFunction traceFolds a n) =
      squareIterate partitionFunction traceFolds a n := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [squareIterate, dagger_compose, ih]

theorem squareIterate_one {a : bordisms.HSHom partitionFunction A A} (ha : bordisms.dagger partitionFunction
    a = a)
    (hn : ‖compose partitionFunction traceFolds A A A a‖ = 1) (n : ℕ) :
    ‖compose partitionFunction traceFolds A A A (squareIterate partitionFunction traceFolds a n)‖ = 1 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    let b := squareIterate partitionFunction traceFolds a n
    have heq : compose partitionFunction traceFolds A A A (compose partitionFunction traceFolds A A A b b) =
        (compose partitionFunction traceFolds A A A b).adjoint.comp (compose partitionFunction traceFolds A
          A A b) := by
      rw [compose_adjoint, show bordisms.dagger partitionFunction b =
        b from squareIterate_self partitionFunction traceFolds ha n]
      ext x
      exact compose_assoc partitionFunction traceFolds b b x
    rw [squareIterate, heq, ContinuousLinearMap.norm_adjoint_comp_self]
    exact (congrArg₂ (· * ·) ih ih).trans (one_mul _)

theorem squareIterate_fixed {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : InBicommutant partitionFunction traceFolds leftFamily)
    {a : bordisms.HSHom partitionFunction A A} (ha : leftFamily A a = a) (n : ℕ) :
    leftFamily A (squareIterate partitionFunction traceFolds a n) = squareIterate partitionFunction traceFolds
      a n := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [squareIterate, multiplier_compose partitionFunction traceFolds hp, ih]

end Wormholes.TracePairingData

module

public import Wormholes.SignScalar
public import Wormholes.GeometricTrace

/-!
# Boundary geometry and the super-trace of a signed category
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData

def geometryOf (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar) :
    ops.BoundaryGeometry.{0} where
  action := action
  carrier := carrier
  twist_invol A := Signed.twist_invol A.pt
  twist_pair A B := Signed.twist_pair A.pt B.pt
  twist := by
    intro A B f
    apply sc_ext
    rw [sc_post, sc_pre, det_twist, det_twist, f.same, cancel_twice]
  swap := by
    intro A B C D f g
    have he : A.cross C = B.cross D :=
      crossing_eq (n := A.pointCount) (m := C.pointCount) (k := B.pointCount) (l := D.pointCount) f.same g.same
    apply sc_ext
    rw [sc_post, sc_pre, det_swap, det_swap, he, cancel_twice, sc_pair, sc_pair, mul_comm]
  assoc := by
    intro A B C D X Y f g h
    apply sc_ext
    simp only [sc_post, sc_pre, det_assoc, one_mul, sc_pair, mul_assoc]
  left := by
    intro A B f
    apply sc_ext
    simp only [sc_post, sc_pre, det_unitL, one_mul, sc_pair, sc_empty]
  right := by
    intro A B f
    apply sc_ext
    simp only [sc_post, sc_pre, det_unitR, one_mul, sc_pair, sc_empty, mul_one]
  toConjugateKetBoundary := m

/-- The super-trace differs from the ordinary trace by the parity sign.
The two signs cancel for two copies. -/
def closure : ops.Supertrace where
  str {A} f := A.paritySign * sc f
  trace_eq_supertrace_twist := by
    intro A f
    change sc f = A.paritySign * sc (ops.post (ops.twist A) f)
    rw [sc_post, det_twist, cancel_twice]

theorem cross_joining : closure.CrossJoining := by
  intro A f g
  change (A.sum A).paritySign * sc (ops.pre (ops.swap A A) (sys.tensor.pair f g)) =
    A.paritySign * sc (sys.tracePairingData.comp f g)
  rw [SignedPoints.paritySign_sum, Int.units_mul_self, one_mul, sc_pre, det_swap, sc_pair, sc_comp]
  exact congrArg (· * (sc f * sc g)) (crossing_diag A.pointCount)

end Wormholes.SignModel

module

public import Wormholes.IntervalGeometry
public import Wormholes.KetBordismDisjointUnion

/-!
# Monoidal conjugation on interval diagrams

Conjugating the flags preserves both the order and the tags of a
disjoint union. Conjugation changes the sign of the frame at each input in the ket bordism,
so the second application applies θ to both boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData

/-- The tensor comparison for conjugation keeps all point labels. -/
def conjugationTensorator (A B : SignedPoints) : ops.Iso (A.bar.sum B.bar) (A.sum B).bar := Signed.ident _

abbrev mu := conjugationTensorator

def toConjugateKetBoundary (A C : SignedPoints) : ops.Iso (C.sum A.bar) (A.sum C.bar).bar :=
  ops.comp (conjugationTensorator A C.bar)
    (ops.comp (ops.pair (ops.ident A.bar) (ops.double C)) (ops.swap C A.bar))

theorem frame_sum (A B : SignedPoints) : frame (A.sum B) = Sum.elim (frame A) (frame B) := by
  funext i
  cases i <;> rfl

@[simp] theorem frame_bar (A : SignedPoints) (i : A.pt) : frame A.bar i = -frame A i := by
  simp [frame, SignedPoints.bar]

theorem conj_pair {A B C D : SignedPoints} (f : sys.Hom A B) (g : sys.Hom C D) :
    conjData.conj (sys.pair f g) = sys.pair (conjData.conj f) (conjData.conj g) := by
  change conjugateBordism (frame (A.sum C)) (frame (B.sum D)) (IntervalDiagram.pair f g) =
    IntervalDiagram.pair (conjugateBordism (frame A) (frame B) f) (conjugateBordism (frame C) (frame D) g)
  erw [frame_sum A C, frame_sum B D, conjugateBordism_pair]

private def conjSigns (A B : SignedPoints) : Signed (A.pt ⊕ B.pt) (A.pt ⊕ B.pt) :=
  Signed.comp (Signed.swap B.pt A.pt) (dualPermutation (frame A) (frame B))

private theorem conj_transport (A B : SignedPoints) (f : IntervalBordism A.pt B.pt) :
    conjugateBordism (frame A) (frame B) f = f.reflect.transport (conjSigns A B) := by
  rw [conjugateBordism, IntervalDiagram.dag, reflect_transport, ← transport_comp]
  rfl

private theorem conjSigns_twice (A B : SignedPoints) :
    Signed.comp (conjSigns A.bar B.bar) (conjSigns A B) =
      Signed.pair (Signed.twist A.pt) (Signed.twist B.pt) := by
  apply Signed.ext
  · ext i
    cases i <;> rfl
  · funext i
    cases i with
    | inl a =>
      change 1 * frame A.bar a * (1 * frame A a) = -1
      rw [one_mul, one_mul, frame_bar, neg_mul, Int.units_mul_self]
    | inr b =>
      change 1 * -frame B.bar b * (1 * -frame B b) = -1
      rw [one_mul, one_mul, frame_bar, neg_neg, mul_neg, Int.units_mul_self]

theorem conj_double {A B : SignedPoints} (f : sys.Hom A B) :
    conjData.conj (conjData.conj f) =
      (show IntervalBordism A.pt B.pt from f).transport (Signed.pair (Signed.twist A.pt)
        (Signed.twist B.pt)) := by
  change conjugateBordism (frame A.bar) (frame B.bar) (conjugateBordism (frame A) (frame B) f) = _
  erw [conj_transport A.bar B.bar, conj_transport A B, reflect_transport, reflect_reflect,
    ← transport_comp, conjSigns_twice A B]
  rfl

/-- The two simultaneous twists cancel on each complete interval. -/
theorem conj_invol {A B : SignedPoints} (f : sys.Hom A B) :
    conjData.conj (conjData.conj f) = f := by
  refine (conj_double f).trans ?_
  rw [← Signed.twist_pair]
  exact transport_twist f

/-- The conjugate of a tensor product agrees with the tensor product of
the conjugates under the boundary comparison. -/
theorem conj_monoidal {A B C D : SignedPoints} (f : sys.Hom A B) (g : sys.Hom C D) :
    ops.post (conjugationTensorator B D) (ops.pre (conjugationTensorator A C) (sys.pair (conjData.conj f)
      (conjData.conj g))) =
      conjData.conj (sys.pair f g) := by
  refine (simul_eq (conjugationTensorator A C) (conjugationTensorator B D) (sys.pair (conjData.conj f)
    (conjData.conj g))).trans ?_
  refine Eq.trans ?_ (conj_pair f g).symm
  change (IntervalDiagram.pair (conjugateBordism (frame A) (frame B) f)
    (conjugateBordism (frame C) (frame D) g)).transport
      (Signed.pair (Signed.ident (A.pt ⊕ C.pt)) (Signed.ident (B.pt ⊕ D.pt))) = _
  rw [Signed.pair_ident, IntervalDiagram.transport_ident]
  rfl

def conjugationOf (E : ops.BoundaryGeometry.{0}) (hm : E.toConjugateKetBoundary = toConjugateKetBoundary) :
    E.ConjugationLaws conjData.conj where
  conjugationTensorator := conjugationTensorator
  monoidal := conj_monoidal
  double := by
    intro A B f
    exact (simul_eq (ops.double A) (ops.double B) f).trans (conj_double f).symm
  dagger := conj_dag
  toConjugateKetBoundary A C := congrFun (congrFun hm A) C

def geometry : ops.BoundaryGeometry.{0} := geometryOf toConjugateKetBoundary

def conjugation : geometry.ConjugationLaws conjData.conj := conjugationOf geometry rfl

end Wormholes.PinPair.IntervalModel

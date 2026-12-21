module

public import Wormholes.SignScalar
public import Wormholes.SignLabelDet
public import Wormholes.KetBordismDisjointUnion

/-!
# Conjugation and ket bordisms for ordered sets of signed points
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData

/-- Conjugating a tagged union preserves the tags and their order. -/
def mu (A B : SignedPoints) : ops.Iso (A.bar.sum B.bar) (A.sum B).bar := Signed.ident _

/-- Identify C ⊔ Ā with the conjugate of A ⊔ C̄ using the symmetry,
the identification C ≃ C̄̄ and the tensorator for conjugation. -/
def toConjugateKetBoundary (A C : SignedPoints) : ops.Iso (C.sum A.bar) (A.sum C.bar).bar :=
  ops.comp (mu A C.bar)
    (ops.comp (ops.pair (ops.ident A.bar) (ops.double C)) (ops.swap C A.bar))

@[simp] theorem det_mu (A B : SignedPoints) : det (mu A B) = 1 :=
  Order.det_ident (A.ord.sum B.ord)

@[simp] theorem sc_conj {A B : SignedPoints} (f : sys.tracePairingData.Hom A B) :
    sc (conjData.conj f) = A.ketSign * B.ketSign * sc f := rfl

@[simp] theorem det_flipBar {A B : SignedPoints} (u : ops.Iso A B) :
    det (SignedPoints.flipBar (A := A) (B := B) u) = A.ketSign * B.ketSign * det u :=
  A.det_flipBar B u

@[simp] theorem det_ketPermutation (A B C D : SignedPoints) :
    det (ops.ketPermutation A B C D) = B.cross C := by
  simp [BoundaryOps.ketPermutation]

/-- The signed source satisfies monoidal conjugation and its double law. -/
def conjugation (E : ops.BoundaryGeometry.{0}) (hm : E.toConjugateKetBoundary = toConjugateKetBoundary) :
    E.ConjugationLaws conjData.conj where
  conjugationTensorator := mu
  monoidal := by
    intro A B C D f g
    have hc : A.cross C = B.cross D := crossing_eq f.same g.same
    apply Arrow.ext
    change det (mu B D) * (det (mu A C) *
      ((A.ketSign * B.ketSign * f.val) * (C.ketSign * D.ketSign * g.val))) =
      (A.sum C).ketSign * (B.sum D).ketSign * (f.val * g.val)
    rw [det_mu, det_mu, one_mul, one_mul, SignedPoints.ketSign_sum, SignedPoints.ketSign_sum, ← hc]
    symm
    calc
      _ = (A.cross C * A.cross C) *
          ((A.ketSign * B.ketSign * f.val) * (C.ketSign * D.ketSign * g.val)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]
  double := by
    intro A B f
    apply Arrow.ext
    change det (ops.double B) * (det (ops.double A) * f.val) =
      A.bar.ketSign * B.bar.ketSign * (A.ketSign * B.ketSign * f.val)
    rw [det_double, det_double, SignedPoints.ketSign_bar, SignedPoints.ketSign_bar]
    symm
    calc
      _ = (A.ketSign * A.ketSign) * (B.ketSign * B.ketSign) * (B.paritySign * (A.paritySign *
        f.val)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  dagger := by
    intro A B f
    apply Arrow.ext
    change B.ketSign * A.ketSign * f.val = A.ketSign * B.ketSign * f.val
    ac_rfl
  toConjugateKetBoundary A C := congrFun (congrFun hm A) C

@[simp] theorem det_ketTensorIso (E : ops.BoundaryGeometry.{0}) (hm : E.toConjugateKetBoundary = toConjugateKetBoundary)
    (A B C D : SignedPoints) :
    det ((conjugation E hm).ketTensorIso A B C D) = A.cross D := by
  change det (ops.comp (ops.pair (ops.ident (B.sum D)) (mu A C))
    (ops.ketPermutation B A.bar D C.bar)) = _
  erw [det_comp, det_pair, det_ident, det_mu, one_mul, det_ketPermutation]
  rfl

/-- Input/output covariance and the ket bordism of a disjoint union. -/
def ketLaws (E : ops.BoundaryGeometry.{0}) (hm : E.toConjugateKetBoundary = toConjugateKetBoundary) :
    (conjugation E hm).KetLaws where
  iso := @SignedPoints.flipBar
  assoc := by
    intro A B C
    change Signed.comp
      (SignedPoints.flipBar (A := A.sum (B.sum C)) (B := (A.sum B).sum C)
        (Signed.reassoc A.pt B.pt C.pt))
      (Signed.comp (Signed.ident _) (Signed.pair (Signed.ident _) (Signed.ident _))) =
      Signed.comp (Signed.ident _)
        (Signed.comp (Signed.pair (Signed.ident _) (Signed.ident _))
          (Signed.reassoc A.pt B.pt C.pt))
    rw [SignedPoints.flipBar_reassoc]
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x | x) <;> rfl
    · funext x
      rcases x with x | x | x <;>
        simp [Signed.comp, Signed.ident, Signed.pair, Signed.reassoc, Signed.withPositiveSigns]
  post := by
    intro A B C u f
    apply sc_ext
    simp only [sc_ketBordism, sc_post, det_pair, det_ident, mul_one]
    ac_rfl
  pre := by
    intro A B C u f
    apply Arrow.ext
    change B.ketSign * (det u * f.val) =
      det (ops.pair (ops.ident C) (SignedPoints.flipBar (A := A) (B := B) u)) * (A.ketSign * f.val)
    erw [det_pair, det_ident, one_mul, det_flipBar]
    symm
    calc
      _ = (A.ketSign * A.ketSign) * (B.ketSign * (det u * f.val)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]
  pair := by
    intro A B C D f g
    have hc : A.cross C = A.cross D := crossing_eq rfl g.same
    apply Arrow.ext
    change det (ops.unitL SignedPoints.empty) * ((A.sum C).ketSign * (f.val * g.val)) =
      det ((conjugation E hm).ketTensorIso A B C D) * ((A.ketSign * f.val) * (C.ketSign * g.val))
    rw [det_unitL, one_mul, det_ketTensorIso]
    rw [SignedPoints.ketSign_sum, hc]
    ac_rfl

end Wormholes.SignModel

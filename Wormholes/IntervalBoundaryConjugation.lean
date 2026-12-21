module

public import Wormholes.BoundaryConjugationLaws
public import Wormholes.IntervalFreedHopkins
public import Wormholes.SignLabelCoherence

/-!
# Conjugation of boundary isomorphisms in the two interval conventions
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms

/-- Normal conjugation is a coherent opposite action on signed boundary maps. -/
theorem normalBoundaryConjugation : ConjugationConvention.BoundaryConjugationLaws normalSystem where
  ident A := SignedPoints.flipDual_ident A
  comp {A C D} v u := SignedPoints.flipDual_comp A C D v u
  natural u := barLabel_twice u
  coherent A := barLabel_double A
  post v f := barMap_post v f

/-- The original conjugation transports outgoing boundary identifications by their full
normal-and-gauge frame comparison. -/
theorem appendix_conj_post {A B C : SignedPoints} (u : ops.Iso B C) (f : sys.Hom A B) :
    conjData.conj (ops.post u f) =
      ops.post (SignedPoints.flipBar (A := B) (B := C) u) (conjData.conj f) := by
  change IntervalBordism A.pt B.pt at f
  change Signed B.pt C.pt at u
  have he : Signed.comp (dualPermutation (frame A) (frame C)) (Signed.pair (Signed.ident A.pt) u) =
      Signed.comp (Signed.pair (SignedPoints.flipBar (A := B) (B := C) u) (Signed.ident A.pt))
        (dualPermutation (frame A) (frame B)) := by
    apply Signed.ext
    · ext i
      cases i <;> rfl
    · funext i
      rcases i with i | i
      · change frame A i * 1 = 1 * frame A i
        simp
      · change -frame C (u.pointEquiv i) * u.weight i =
          (SignedPoints.flipBar (A := B) (B := C) u).weight i * -frame B i
        rw [neg_mul, mul_neg, frame_natural]
  change ((f.transport (Signed.pair (Signed.ident A.pt) u)).transport
    (dualPermutation (frame A) (frame C))).dag = _
  erw [← transport_comp, he, transport_comp, dag_transport]
  rfl

/-- The appendix convention also gives a coherent opposite action; its
double comparison is the central spin twist. -/
theorem appendixBoundaryConjugation : ConjugationConvention.BoundaryConjugationLaws appendixSystem where
  ident A := SignedPoints.flipBar_ident A
  comp {A C D} v u := SignedPoints.flipBar_comp A C D v u
  natural {A C} u := by
    change Signed A.pt C.pt at u
    change Signed.comp
      (SignedPoints.flipBar (A := A.bar) (B := C.bar) (SignedPoints.flipBar (A := A) (B := C) u))
        (Signed.twist A.pt) = Signed.comp (Signed.twist C.pt) u
    rw [SignedPoints.flipBar_twice]
    apply Signed.ext
    · rfl
    · funext i
      change u.weight i * -1 = -1 * u.weight i
      exact mul_comm _ _
  coherent A := by
    change SignedPoints.flipBar (A := A) (B := A.bar.bar) (Signed.twist A.pt) = Signed.twist A.pt
    apply Signed.ext
    · rfl
    · funext i
      change (A.gaugeSign i * (-1 * (-1 * A.gaugeSign i))) * ((A.normalSign i * A.normalSign i) * -1) = -1
      simp [Int.units_mul_self]
  post v f := appendix_conj_post v f

end Wormholes.PinPair.IntervalModel.NormalConjugation

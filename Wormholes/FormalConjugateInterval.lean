module

public import Wormholes.FormalConjugateCoherence
public import Wormholes.IntervalFreedHopkins

/-! # Conjugating twice in the two interval examples -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms

/-- In the presentation using Appendix A of v1, the identification with
the double conjugate is the twist. Changing the outgoing identification
by this twist commutes with conjugation of intervals. -/
theorem appendixCoherent : ConjugationConvention.FormalBoundary.Coherent geometry := by
  intro A C f
  change IntervalBordism A.pt C.pt at f
  have hc : frame C.bar.bar = frame C := by
    funext i
    simp [frame, SignedPoints.bar]
  change conjugateBordism (frame A) (frame C.bar.bar) (IntervalDiagram.post (Signed.twist C.pt) f) =
    IntervalDiagram.post (Signed.twist C.pt) (conjugateBordism (frame A) (frame C) f)
  rw [hc]
  have he : Signed.comp (dualPermutation (frame A) (frame C))
      (Signed.pair (Signed.ident A.pt) (Signed.twist C.pt)) =
      Signed.comp (Signed.pair (Signed.twist C.pt) (Signed.ident A.pt))
        (dualPermutation (frame A) (frame C)) := by
    apply Signed.ext
    · ext i
      cases i <;> rfl
    · funext i
      cases i <;>
        simp [Signed.comp, Signed.pair, Signed.twist, Signed.ident, dualPermutation]
  change ((f.transport (Signed.pair (Signed.ident A.pt) (Signed.twist C.pt))).transport
    (dualPermutation (frame A) (frame C))).dag = _
  rw [← transport_comp, he, transport_comp, dag_transport]
  rfl

/-- Conjugation preserves the identification with the double conjugate. -/
theorem normalCoherent : ConjugationConvention.FormalBoundary.Coherent normalGeometry := by
  intro A C f
  change barMap (normalOps.post (normalOps.double C) f) =
    normalOps.post (normalOps.double C.bar) (barMap f)
  erw [barMap_post, barLabel_double]
  rfl

end Wormholes.PinPair.IntervalModel.NormalConjugation

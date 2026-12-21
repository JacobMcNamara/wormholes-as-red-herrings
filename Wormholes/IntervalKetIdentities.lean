module

public import Wormholes.IntervalConjugation
public import Wormholes.SignLabels

/-!
# Naturality of the ket bordism in the interval model

The signed relabelings are compared at the level of individual interval
ends. At an input the frame factor changes by the two normal signs and
the two conjugation signs. The outgoing boundary identification stays fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData

theorem frame_natural (A B : SignedPoints) (u : Signed A.pt B.pt) (x : A.pt) :
    (SignedPoints.flipBar (A := A) (B := B) u).weight x * frame A x = frame B (u.pointEquiv x) * u.weight x := by
  rw [SignedPoints.flipBar_weight, frame, frame]
  calc
    _ = (A.gaugeSign x * A.gaugeSign x) * (A.normalSign x * A.normalSign x) * (-(B.gaugeSign (u.pointEquiv
      x) * B.normalSign (u.pointEquiv x)) * u.weight x) := by
      simp only [mul_neg, neg_mul]
      ac_rfl
    _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

section
variable {α β γ δ : Type}

private theorem ketBordism_post_with_frames (a : α → ℤˣ) (u : Signed β γ) (f : IntervalBordism α β) :
    ketBordism a γ (IntervalDiagram.post u f) =
      IntervalDiagram.post (Signed.pair u (Signed.ident α)) (ketBordism a β f) := by
  rw [ketBordism_apply, IntervalDiagram.post, ← transport_comp, IntervalDiagram.post,
    ketBordism_apply, ← transport_comp]
  apply congrArg (fun s => f.transport s)
  apply Signed.ext
  · ext i
    cases i <;> rfl
  · funext i
    cases i <;> simp [Signed.comp, Signed.pair, Signed.ident, ketPermutation]

private theorem ketBordism_pre_with_frames (a : α → ℤˣ) (b : β → ℤˣ) (u t : Signed α β)
    (he : t.pointEquiv = u.pointEquiv) (hw : ∀ x, t.weight x * a x = b (u.pointEquiv x) * u.weight x)
      (f : IntervalBordism α γ) :
    ketBordism b γ (f.transport (Signed.pair u (Signed.ident γ))) =
      IntervalDiagram.post (Signed.pair (Signed.ident γ) t) (ketBordism a γ f) := by
  rw [ketBordism_apply, ← transport_comp, IntervalDiagram.post, ketBordism_apply, ← transport_comp]
  apply congrArg (fun s => f.transport s)
  apply Signed.ext
  · ext i
    cases i with
    | inl x =>
      change Sum.inr (Sum.inr (u.pointEquiv x)) = Sum.inr (Sum.inr (t.pointEquiv x))
      rw [he]
    | inr x => rfl
  · funext i
    cases i with
    | inl x => exact (hw x).symm
    | inr x => rfl

private theorem ketBordism_pair_with_frames (a : α → ℤˣ) (c : γ → ℤˣ) (f : IntervalBordism α β)
    (g : IntervalBordism γ δ) :
    (ketBordism (Sum.elim a c) (β ⊕ δ) (pair f g)).transport
        (Signed.pair (Signed.unitL Empty) (Signed.ident ((β ⊕ δ) ⊕ (α ⊕ γ)))) =
      IntervalDiagram.post (Signed.withPositiveSigns (Equiv.sumSumSumComm β α δ γ))
        (pair (ketBordism a β f) (ketBordism c δ g)) := by
  simp only [ketBordism_apply, IntervalDiagram.post, IntervalDiagram.pair, ← transport_pair, ← transport_comp]
  apply congrArg (fun s => (f.sum g).transport s)
  apply Signed.ext
  · apply Equiv.ext
    rintro ((i | i) | (i | i)) <;> rfl
  · funext i
    rcases i with (i | i) | (i | i) <;>
      simp [Signed.comp, Signed.pair, Signed.ident, Signed.withPositiveSigns, Signed.unitL,
        Equiv.sumSumSumComm, ketPermutation]

end

/-- The boundary shuffle keeps all signs and interchanges the two
middle summands. -/
theorem ketPermutation_eq (A B C D : SignedPoints) :
    ops.ketPermutation A B C D = Signed.withPositiveSigns (Equiv.sumSumSumComm A.pt B.pt C.pt D.pt) := by
  apply Signed.ext
  · apply Equiv.ext
    rintro ((i | i) | (i | i)) <;> rfl
  · funext i
    rcases i with (i | i) | (i | i) <;> rfl

theorem ketBordism_post {A B C : SignedPoints} (u : ops.Iso B C) (f : sys.Hom A B) :
    ketBordisms.ketBordism A C (ops.post u f) =
      ops.post (ops.pair u (ops.ident A.bar)) (ketBordisms.ketBordism A B f) :=
  ketBordism_post_with_frames (frame A) u f

theorem ketBordism_pre {A B C : SignedPoints} (u : ops.Iso A B) (f : sys.Hom A C) :
    ketBordisms.ketBordism B C (ops.pre u f) =
      ops.post (ops.pair (ops.ident C) (SignedPoints.flipBar (A := A) (B := B) u))
        (ketBordisms.ketBordism A C f) := by
  erw [pre_eq u f]
  exact ketBordism_pre_with_frames (frame A) (frame B) u (SignedPoints.flipBar (A := A) (B := B) u)
    rfl (frame_natural A B u) f

section
variable (E : ops.BoundaryGeometry.{0}) (hm : E.toConjugateKetBoundary = toConjugateKetBoundary)

theorem ketTensorIso_eq (A B C D : SignedPoints) :
    (conjugationOf E hm).ketTensorIso A B C D =
      Signed.withPositiveSigns (Equiv.sumSumSumComm B.pt A.pt D.pt C.pt) := by
  change Signed.comp (Signed.pair (Signed.ident (B.pt ⊕ D.pt)) (Signed.ident (A.pt ⊕ C.pt)))
    (ops.ketPermutation B A.bar D C.bar) = _
  erw [ketPermutation_eq, Signed.pair_ident, Signed.ident_comp]
  rfl

theorem ketBordism_pair {A B C D : SignedPoints} (f : sys.Hom A B) (g : sys.Hom C D) :
    ops.pre (ops.unitL SignedPoints.empty)
        (ketBordisms.ketBordism (A.sum C) (B.sum D) (sys.pair f g)) =
      ops.post ((conjugationOf E hm).ketTensorIso A B C D)
        (sys.pair (ketBordisms.ketBordism A B f) (ketBordisms.ketBordism C D g)) := by
  erw [pre_eq, ketTensorIso_eq]
  change (IntervalDiagram.ketBordism (frame (A.sum C)) (B.pt ⊕ D.pt) (IntervalDiagram.pair f g)).transport
      (Signed.pair (Signed.unitL Empty) (Signed.ident ((B.pt ⊕ D.pt) ⊕ (A.pt ⊕ C.pt)))) = _
  erw [frame_sum]
  exact ketBordism_pair_with_frames (frame A) (frame C) f g

/-- The endpoint and disjoint-union laws for the ket bordism. -/
def ketLawsOf : (conjugationOf E hm).KetLaws where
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
      rintro (i | i | i) <;> rfl
    · funext i
      rcases i with i | i | i <;> rfl
  post := ketBordism_post
  pre := ketBordism_pre
  pair := ketBordism_pair E hm

end

def ketLaws : conjugation.KetLaws := ketLawsOf geometry rfl

end Wormholes.PinPair.IntervalModel

module

public import Wormholes.IntervalNormalConjugation
public import Wormholes.SignLabels

/-!
# The endpoints of |N⟩_Bord for conjugation using the outward normal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

theorem normalFrame_natural (A B : SignedPoints) (u : Signed A.pt B.pt) (x : A.pt) :
    (SignedPoints.flipDual (A := A) (B := B) u).weight x * A.normalSign x = B.normalSign (u.pointEquiv x) *
      u.weight x := by
  rw [SignedPoints.flipDual_weight]
  calc
    _ = (A.normalSign x * A.normalSign x) * (B.normalSign (u.pointEquiv x) * u.weight x) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, one_mul]

theorem normalFlip_reassoc (A B C : SignedPoints) :
    SignedPoints.flipDual (A := A.sum (B.sum C)) (B := (A.sum B).sum C)
      (Signed.reassoc A.pt B.pt C.pt) = Signed.reassoc A.pt B.pt C.pt := by
  apply Signed.ext
  · rfl
  · funext i
    rcases i with i | i | i
    · change A.normalSign i * A.normalSign i * 1 = 1
      rw [Int.units_mul_self, one_mul]
    · change B.normalSign i * B.normalSign i * 1 = 1
      rw [Int.units_mul_self, one_mul]
    · change C.normalSign i * C.normalSign i * 1 = 1
      rw [Int.units_mul_self, one_mul]

section
variable {α β γ δ : Type}

theorem normalRaw_ketBordism_post (a : α → ℤˣ) (u : Signed β γ) (f : IntervalBordism α β) :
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

theorem normalRaw_ketBordism_pre (a : α → ℤˣ) (b : β → ℤˣ) (u t : Signed α β)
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

theorem normalRaw_ketBordism_pair (a : α → ℤˣ) (c : γ → ℤˣ) (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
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
end Wormholes.PinPair.IntervalModel.NormalConjugation

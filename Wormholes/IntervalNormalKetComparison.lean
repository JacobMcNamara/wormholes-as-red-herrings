module

public import Wormholes.IntervalNormalConjugation

/-!
# The ket bordism for conjugation given by the normal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram

/-- In |N⟩_Bord only the output Ā changes frame. -/
theorem ketBordism_compare {A B : SignedPoints} (f : sys.Hom A B) :
    source.ketBordism A B f =
      ops.post (ops.pair (ops.ident B) (changeFrame A)) (sys.ketBordism A B f) := by
  change IntervalBordism A.pt B.pt at f
  change f.transport (ketPermutation A.normalSign B.pt) =
    (f.transport (ketPermutation (frame A) B.pt)).transport
      (Signed.pair (Signed.ident Empty) (Signed.pair (Signed.ident B.pt)
        (changeFrame A : Signed A.pt A.pt)))
  rw [← transport_comp]
  apply congrArg (fun s => f.transport s)
  apply Signed.ext
  · apply Equiv.ext
    rintro (i | i) <;> rfl
  · funext i
    cases i with
    | inl i =>
      change A.normalSign i = -A.gaugeSign i * -(A.gaugeSign i * A.normalSign i)
      simp [← mul_assoc, Int.units_mul_self]
    | inr i => exact (one_mul _).symm

end Wormholes.PinPair.IntervalModel.NormalConjugation

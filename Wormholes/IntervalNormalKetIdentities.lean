module

public import Wormholes.IntervalNormalKetEndpoints
public import Wormholes.IntervalNormalConjugationLaws
public import Wormholes.KetBordismDisjointUnion

/-!
# The ket bordism for conjugation given by the normal

The identification at the new output uses the normal sign alone.
The identification of A with Ā̄ now acts by +1 on every point of A.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

/-- Conjugating a boundary relabeling changes its two normal frames. -/
def normalBarIso {A B : SignedPoints} (u : normalOps.Iso A B) :
    normalOps.Iso A.bar B.bar := SignedPoints.flipDual (A := A) (B := B) u

@[simp] theorem normalBarIso_pointEquiv {A B : SignedPoints} (u : normalOps.Iso A B) :
    (normalBarIso u).pointEquiv = u.pointEquiv := rfl

@[simp] theorem normalBarIso_weight {A B : SignedPoints} (u : normalOps.Iso A B) (x : A.pt) :
    (normalBarIso u).weight x = (A.normalSign x * B.normalSign (u.pointEquiv x)) * u.weight x := rfl

theorem normalKetPermutation_eq (A B C D : SignedPoints) :
    normalOps.ketPermutation A B C D =
      Signed.withPositiveSigns (Equiv.sumSumSumComm A.pt B.pt C.pt D.pt) := by
  apply Signed.ext
  · apply Equiv.ext
    rintro ((i | i) | (i | i)) <;> rfl
  · funext i
    rcases i with (i | i) | (i | i) <;> rfl

theorem normalKetBordism_post {A B C : SignedPoints} (u : normalOps.Iso B C) (f : source.Hom A B) :
    normalKetBordisms.ketBordism A C (normalOps.post u f) =
      normalOps.post (normalOps.pair u (normalOps.ident A.bar))
        (normalKetBordisms.ketBordism A B f) :=
  normalRaw_ketBordism_post A.normalSign u f

theorem normalKetBordism_pre {A B C : SignedPoints} (u : normalOps.Iso A B) (f : source.Hom A C) :
    normalKetBordisms.ketBordism B C (normalOps.pre u f) =
      normalOps.post (normalOps.pair (normalOps.ident C) (normalBarIso u))
        (normalKetBordisms.ketBordism A C f) := by
  erw [normalPre_eq u f]
  exact normalRaw_ketBordism_pre A.normalSign B.normalSign u (normalBarIso u)
    rfl (normalFrame_natural A B u) f

theorem normalKetTensorIso_eq (A B C D : SignedPoints) :
    normalLaws.ketTensorIso A B C D =
      Signed.withPositiveSigns (Equiv.sumSumSumComm B.pt A.pt D.pt C.pt) := by
  change Signed.comp (Signed.pair (Signed.ident (B.pt ⊕ D.pt)) (Signed.ident (A.pt ⊕ C.pt)))
    (normalOps.ketPermutation B A.bar D C.bar) = _
  erw [normalKetPermutation_eq, Signed.pair_ident, Signed.ident_comp]
  rfl

theorem normalKetBordism_pair {A B C D : SignedPoints} (f : source.Hom A B) (g : source.Hom C D) :
    normalOps.pre (normalOps.unitL SignedPoints.empty)
        (normalKetBordisms.ketBordism (A.sum C) (B.sum D) (source.pair f g)) =
      normalOps.post (normalLaws.ketTensorIso A B C D)
        (source.pair (normalKetBordisms.ketBordism A B f) (normalKetBordisms.ketBordism C D g)) := by
  erw [normalPre_eq, normalKetTensorIso_eq]
  exact normalRaw_ketBordism_pair A.normalSign C.normalSign f g

/-- Endpoint covariance and monoidal coherence of the ket bordism defined using the normal. -/
def normalKetLaws : normalLaws.KetLaws where
  iso := @normalBarIso
  assoc := by
    intro A B C
    change Signed.comp
      (SignedPoints.flipDual (A := A.sum (B.sum C)) (B := (A.sum B).sum C)
        (Signed.reassoc A.pt B.pt C.pt))
      (Signed.comp (Signed.ident _) (Signed.pair (Signed.ident _) (Signed.ident _))) =
      Signed.comp (Signed.ident _)
        (Signed.comp (Signed.pair (Signed.ident _) (Signed.ident _))
          (Signed.reassoc A.pt B.pt C.pt))
    rw [normalFlip_reassoc]
    apply Signed.ext
    · apply Equiv.ext
      rintro (i | i | i) <;> rfl
    · funext i
      rcases i with i | i | i <;> rfl
  post := normalKetBordism_post
  pre := normalKetBordism_pre
  pair := normalKetBordism_pair

end Wormholes.PinPair.IntervalModel.NormalConjugation

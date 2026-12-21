module

public import Wormholes.IntervalNormalOps

/-! # Conjugation using the outward normal and Ā̄ = A -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

/-- Normal conjugation preserves the labels and order of a disjoint union. -/
def normalMu (A B : SignedPoints) : normalOps.Iso (A.bar.sum B.bar) (A.sum B).bar :=
  Signed.ident _

/-- Exchange C and Ā, identify C with C̄̄, then use monoidality of conjugation. -/
def normalToConjugateKetBoundary (A C : SignedPoints) : normalOps.Iso (C.sum A.bar) (A.sum C.bar).bar :=
  normalOps.comp (normalMu A C.bar)
    (normalOps.comp (normalOps.pair (normalOps.ident A.bar) (normalOps.double C))
      (normalOps.swap C A.bar))

def normalGeometry : normalOps.BoundaryGeometry.{0} := normalGeometryOf normalToConjugateKetBoundary

theorem normalMonoidal {A B C D : SignedPoints} (f : source.Hom A B) (g : source.Hom C D) :
    normalOps.post (normalMu B D)
      (normalOps.pre (normalMu A C) (source.pair (barMap f) (barMap g))) =
        barMap (source.pair f g) := by
  erw [normalSimul_eq]
  change (IntervalDiagram.pair (barMap f) (barMap g)).transport
    (Signed.pair (Signed.ident (A.pt ⊕ C.pt)) (Signed.ident (B.pt ⊕ D.pt))) = _
  erw [Signed.pair_ident, IntervalDiagram.transport_ident]
  exact (barMap_pair f g).symm

/-- Double conjugation uses A = Ā̄. The twist θ_A still acts by −1 at each point. -/
theorem normalDouble {A B : SignedPoints} (f : source.Hom A B) :
    normalOps.post (normalOps.double B) (normalOps.pre (normalOps.double A) f) =
      barMap (barMap f) := by
  erw [normalSimul_eq]
  change f.transport (Signed.pair (Signed.ident A.pt) (Signed.ident B.pt)) = _
  erw [Signed.pair_ident, IntervalDiagram.transport_ident]
  exact (barMap_twice f).symm

def normalLaws : normalGeometry.ConjugationLaws conjugation.conj where
  conjugationTensorator := normalMu
  monoidal := normalMonoidal
  double := normalDouble
  dagger := barMap_dagger
  toConjugateKetBoundary _ _ := rfl

/-- Normal conjugation is functorial on all composable interval diagrams. -/
theorem normalComposition {A B C : SignedPoints} (g : source.Hom B C) (f : source.Hom A B) :
    conjugation.conj (source.comp g f) =
      source.comp (conjugation.conj g) (conjugation.conj f) :=
  barMap_comp g f

end Wormholes.PinPair.IntervalModel.NormalConjugation

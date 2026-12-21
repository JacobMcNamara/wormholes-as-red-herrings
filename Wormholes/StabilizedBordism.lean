module

public import Wormholes.StabilizedMatching
public import Wormholes.StabilizedMapLaws
public import Wormholes.StabilizedStrandMaps
public import Wormholes.IntervalHermitianStructure

/-!
# Interval bordisms as matchings of marked frames

The incoming summand has input flag `true`, and the outgoing summand
has input flag `false`. The equivalence retains every interval and circle.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.PointFrames

open SignModel PinPoint PinPoint.Stable Stable IntervalDiagram

def bordismEnds (A B : SignedPoints) : Ends (A.pt ⊕ B.pt) where
  pointData := Sum.elim (atPt A) (atPt B)
  input := Sum.elim (fun _ => true) (fun _ => false)

def bordismEquiv (A B : SignedPoints) : IntervalBordism A.pt B.pt ≃ Matching (bordismEnds A B) :=
  matchingEquiv (bordismEnds A B)

def encodeBordism (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) : Matching (bordismEnds A B) :=
  bordismEquiv A B f

@[simp] theorem encodeBordism_mate (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism A B f).mate x = f.gluingData.mate x := rfl

@[simp] theorem encodeBordism_label (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism A B f).label x =
      strand ((bordismEnds A B).pointData x) ((bordismEnds A B).pointData (f.gluingData.mate x))
        ((bordismEnds A B).input x) ((bordismEnds A B).input (f.gluingData.mate x)) (f.gluingData.weight x) :=
          rfl

@[simp] theorem encodeBordism_circles (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    (encodeBordism A B f).circles = circleEquiv f.gluingData.closed := rfl

@[simp] theorem encodeBordism_toDiagram (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    (encodeBordism A B f).toDiagram = f := (bordismEquiv A B).symm_apply_apply f

theorem encodeBordism_injective (A B : SignedPoints) : Function.Injective (encodeBordism A B) :=
  (bordismEquiv A B).injective

theorem encodeBordism_surjective (A B : SignedPoints) : Function.Surjective (encodeBordism A B) :=
  (bordismEquiv A B).surjective

@[simp] theorem bordismEnds_bar_pointData (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds A.bar B.bar).pointData x = bar ((bordismEnds A B).pointData x) := by
  cases x with
  | inl x => exact atPt_bar A x
  | inr x => exact atPt_bar B x

@[simp] theorem bordismEnds_bar_input (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds A.bar B.bar).input x = (bordismEnds A B).input x := rfl

@[simp] theorem bordismEnds_dual_pointData (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds B.dual A.dual).pointData (Sum.swap x) = dual ((bordismEnds A B).pointData x) := by
  cases x with
  | inl x => exact atPt_dual A x
  | inr x => exact atPt_dual B x

@[simp] theorem bordismEnds_swap_input (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds B A).input (Sum.swap x) = !((bordismEnds A B).input x) := by
  cases x <;> rfl

end Wormholes.PinPair.PointFrames

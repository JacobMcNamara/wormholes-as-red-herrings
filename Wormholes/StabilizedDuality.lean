module

public import Wormholes.StabilizedConjugation

/-!
# Duality of interval bordisms in the stabilized frame

Duality exchanges incoming and outgoing positions and dualizes
their normals. The intrinsic quaternion and all circles stay unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint PinPoint.Stable SignModel

namespace IntervalDiagram

variable {α β : Type*}

theorem dualPermutation_mate (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) (x : α ⊕ β) :
    (f.transport (dualPermutation u v)).gluingData.mate (Sum.swap x) = Sum.swap (f.gluingData.mate x) := by
  exact IntervalGluingData.transport_mate f.gluingData (dualPermutation u v) x

theorem dualPermutation_weight (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) (x : α ⊕ β) :
    (f.transport (dualPermutation u v)).gluingData.weight (Sum.swap x) =
      conjFlags u v x * conjFlags u v (f.gluingData.mate x) * f.gluingData.weight x := by
  exact IntervalGluingData.transport_weight f.gluingData (dualPermutation u v) x

end IntervalDiagram

namespace PointFrames

open Stable IntervalDiagram

theorem bordism_dualSigns (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    conjFlags A.normalSign B.normalSign x = edgeDualSign ((bordismEnds A B).pointData x)
      ((bordismEnds A B).input x) := by
  cases x <;> simp [conjFlags, bordismEnds, edgeDualSign]

theorem bordismEnds_dual_input (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds B.dual A.dual).input (Sum.swap x) = !((bordismEnds A B).input x) := by
  cases x <;> rfl

theorem encodeBordism_dual_mate (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism B.dual A.dual (IntervalModel.dualHom f)).mate (Sum.swap x) =
      Sum.swap ((encodeBordism A B f).mate x) := dualPermutation_mate A.normalSign B.normalSign f x

theorem encodeBordism_dual_label (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism B.dual A.dual (IntervalModel.dualHom f)).label (Sum.swap x) =
      (encodeBordism A B f).label x := by
  change IntervalBordism A.pt B.pt at f
  change strand ((bordismEnds B.dual A.dual).pointData (Sum.swap x))
    ((bordismEnds B.dual A.dual).pointData ((f.transport (dualPermutation A.normalSign
      B.normalSign)).gluingData.mate (Sum.swap x)))
    ((bordismEnds B.dual A.dual).input (Sum.swap x))
    ((bordismEnds B.dual A.dual).input ((f.transport (dualPermutation A.normalSign
      B.normalSign)).gluingData.mate (Sum.swap x)))
    ((f.transport (dualPermutation A.normalSign B.normalSign)).gluingData.weight (Sum.swap x)) = _
  rw [dualPermutation_mate, dualPermutation_weight, bordism_dualSigns, bordism_dualSigns]
  erw [bordismEnds_dual_pointData A B x, bordismEnds_dual_pointData A B (f.gluingData.mate x),
    bordismEnds_dual_input A B x, bordismEnds_dual_input A B (f.gluingData.mate x)]
  exact strand_dual _ _ _ _ _

@[simp] theorem encodeBordism_dual_circles (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    (encodeBordism B.dual A.dual (IntervalModel.dualHom f)).circles = (encodeBordism A B f).circles := rfl

end PointFrames
end Wormholes.PinPair

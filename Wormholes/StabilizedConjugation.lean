module

public import Wormholes.StabilizedBordism

/-!
# Conjugation preserves the intrinsic stabilized matching

Reversing the auxiliary direction changes the sign coordinates of an
edge but preserves its quaternion, its mate, and every circle holonomy.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint PinPoint.Stable SignModel

namespace Stable

variable {α : Type*}

def Ends.conjugate (m : Ends α) : Ends α where
  pointData x := bar (m.pointData x)
  input := m.input

theorem Ends.dirs_conjugate (m : Ends α) (x y : α) :
    m.conjugate.dirs x y = m.dirs x y := by
  apply Prod.ext
  · rfl
  · change (!(m.pointData x).negativeGauge ^^ !(m.pointData y).negativeGauge) =
      ((m.pointData x).negativeGauge ^^ (m.pointData y).negativeGauge)
    cases (m.pointData x).negativeGauge <;> cases (m.pointData y).negativeGauge <;> rfl

@[simp] theorem Ends.conjugate_conjugate (m : Ends α) : m.conjugate.conjugate = m := by
  cases m with
  | mk pointData input =>
    change Ends.mk (fun x => bar (bar (pointData x))) input = Ends.mk pointData input
    congr 1
    funext x
    exact bar_bar (pointData x)

namespace Matching

variable {m n : Ends α}

def reframe (p : Matching m) (h : m = n) : Matching n := h ▸ p

@[simp] theorem reframe_mate (p : Matching m) (h : m = n) (x : α) :
    (p.reframe h).mate x = p.mate x := by subst n; rfl

@[simp] theorem reframe_label (p : Matching m) (h : m = n) (x : α) :
    (p.reframe h).label x = p.label x := by subst n; rfl

@[simp] theorem reframe_circles (p : Matching m) (h : m = n) :
    (p.reframe h).circles = p.circles := by subst n; rfl

def conjugate (p : Matching m) : Matching m.conjugate where
  mate := p.mate
  label := p.label
  circles := p.circles
  twice := p.twice
  active := p.active
  proj x := (p.proj x).trans (m.dirs_conjugate x (p.mate x)).symm
  reverse := p.reverse

@[simp] theorem conjugate_mate (p : Matching m) (x : α) : p.conjugate.mate x = p.mate x := rfl
@[simp] theorem conjugate_label (p : Matching m) (x : α) : p.conjugate.label x = p.label x := rfl
@[simp] theorem conjugate_circles (p : Matching m) : p.conjugate.circles = p.circles := rfl

@[simp] theorem conjugate_conjugate (p : Matching m) :
    p.conjugate.conjugate.reframe m.conjugate_conjugate = p := by
  apply Matching.ext
  · funext x; simp
  · funext x; simp
  · simp

end Matching
end Stable

namespace IntervalDiagram

variable {α β : Type*}

def conjFlags (u : α → ℤˣ) (v : β → ℤˣ) : α ⊕ β → ℤˣ := Sum.elim u (fun x => -v x)

theorem conjugateBordism_transport (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) :
    conjugateBordism u v f = f.reflect.transport ⟨Equiv.refl _, conjFlags u v⟩ := by
  rw [conjugateBordism, IntervalDiagram.dag, reflect_transport, ← transport_comp]
  apply congrArg f.reflect.transport
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    cases x <;> simp [Signed.comp, Signed.swap, dualPermutation, conjFlags]

@[simp] theorem conjugateBordism_mate (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) (x : α ⊕ β) :
    (conjugateBordism u v f).gluingData.mate x = f.gluingData.mate x := by
  rw [conjugateBordism_transport]
  rfl

theorem conjugateBordism_weight (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) (x : α ⊕ β) :
    (conjugateBordism u v f).gluingData.weight x = -(conjFlags u v x * conjFlags u v (f.gluingData.mate x)
      * f.gluingData.weight x) := by
  rw [conjugateBordism_transport]
  change conjFlags u v x * conjFlags u v (f.gluingData.mate x) * f.gluingData.reflect.weight x = _
  rw [IntervalGluingData.reflect_weight_active _ _ (f.full x), mul_neg]

@[simp] theorem conjugateBordism_closed (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) :
    (conjugateBordism u v f).gluingData.closed = f.gluingData.closed := rfl

end IntervalDiagram

namespace PointFrames

open Stable IntervalDiagram

theorem bordismEnds_bar (A B : SignedPoints) : (bordismEnds A.bar B.bar) = (bordismEnds A B).conjugate := by
  change Ends.mk _ _ = Ends.mk _ _
  congr 1
  funext x
  exact bordismEnds_bar_pointData A B x

theorem bordism_conjugateSigns (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    conjFlags (IntervalModel.frame A) (IntervalModel.frame B) x =
      edgeConjugationSign ((bordismEnds A B).pointData x) ((bordismEnds A B).input x) := by
  cases x <;> simp [conjFlags, IntervalModel.frame, bordismEnds, edgeConjugationSign, edgeDualSign]

@[simp] theorem encodeBordism_conjugate_mate (A B : SignedPoints) (f : IntervalModel.sys.Hom A B)
    (x : A.pt ⊕ B.pt) :
    (encodeBordism A.bar B.bar (IntervalModel.conjData.conj f)).mate x = (encodeBordism A B f).mate x := by
  exact conjugateBordism_mate _ _ f x

@[simp] theorem encodeBordism_conjugate_label (A B : SignedPoints) (f : IntervalModel.sys.Hom A B)
    (x : A.pt ⊕ B.pt) :
    (encodeBordism A.bar B.bar (IntervalModel.conjData.conj f)).label x = (encodeBordism A B f).label x := by
  change IntervalBordism A.pt B.pt at f
  change strand ((bordismEnds A.bar B.bar).pointData x)
    ((bordismEnds A.bar B.bar).pointData ((conjugateBordism (IntervalModel.frame A)
      (IntervalModel.frame B) f).gluingData.mate x))
    ((bordismEnds A.bar B.bar).input x)
    ((bordismEnds A.bar B.bar).input ((conjugateBordism (IntervalModel.frame A)
      (IntervalModel.frame B) f).gluingData.mate x))
    ((conjugateBordism (IntervalModel.frame A) (IntervalModel.frame B) f).gluingData.weight x) = _
  rw [conjugateBordism_mate, conjugateBordism_weight, bordism_conjugateSigns, bordism_conjugateSigns]
  simp only [bordismEnds_bar_pointData, bordismEnds_bar_input, strand_conjugate]
  rfl

@[simp] theorem encodeBordism_conjugate_circles (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    (encodeBordism A.bar B.bar (IntervalModel.conjData.conj f)).circles = (encodeBordism A B f).circles := rfl

theorem encodeBordism_conjugate (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    encodeBordism A.bar B.bar (IntervalModel.conjData.conj f) =
      (encodeBordism A B f).conjugate.reframe (bordismEnds_bar A B).symm := by
  apply Matching.ext
  · funext x
    exact (encodeBordism_conjugate_mate A B f x).trans
      ((encodeBordism A B f).conjugate.reframe_mate (bordismEnds_bar A B).symm x).symm
  · funext x
    exact (encodeBordism_conjugate_label A B f x).trans
      ((encodeBordism A B f).conjugate.reframe_label (bordismEnds_bar A B).symm x).symm
  · exact (encodeBordism_conjugate_circles A B f).trans
      ((encodeBordism A B f).conjugate.reframe_circles (bordismEnds_bar A B).symm).symm

end PointFrames
end Wormholes.PinPair

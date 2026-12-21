module

public import Wormholes.StabilizedCircles
public import Wormholes.IntervalDiagram

/-!
# Complete frame-labeled interval matchings and their sign coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped Classical

variable {α : Type*}

structure Ends (α : Type*) where
  pointData : α → Point
  input : α → Bool

namespace Ends
variable (m : Ends α) (x y : α)

def dirs := directions (m.pointData x) (m.pointData y) (m.input x) (m.input y)

def transport := strandEquiv (m.pointData x) (m.pointData y) (m.input x) (m.input y)

theorem val_transport (s : ℤˣ) :
    (m.transport x y s).val = strand (m.pointData x) (m.pointData y) (m.input x) (m.input y) s :=
  rfl

theorem transport_inv (s : ℤˣ) :
    (m.transport y x (-s)).val = (m.transport x y s).val⁻¹ := strand_inv _ _ _ _ _

end Ends

/-- A perfect matching whose oriented edge transports lie in the
two-axis frame group, with one unoriented holonomy per closed circle. -/
@[ext] structure Matching (m : Ends α) where
  mate : α → α
  label : α → FrameLifts
  circles : Multiset Holonomy
  twice : Function.Involutive mate
  active : ∀ x, mate x ≠ x
  proj : ∀ x, project (label x) = m.dirs x (mate x)
  reverse : ∀ x, label (mate x) = (label x)⁻¹

variable (m : Ends α)

def ofDiagram (f : IntervalDiagram α) : Matching m where
  mate := f.gluingData.mate
  label x := (m.transport x (f.gluingData.mate x) (f.gluingData.weight x)).val
  circles := circleEquiv f.gluingData.closed
  twice := f.valid.inv
  active := f.full
  proj x := (m.transport x _ _).property
  reverse x := by
    rw [f.valid.inv x,f.valid.rev x (f.full _),m.transport_inv]

namespace Matching

variable {m} (p : Matching m)

def signAt (x : α) : ℤˣ := (m.transport x (p.mate x)).symm ⟨p.label x,p.proj x⟩

theorem realizes (x : α) :
    (m.transport x (p.mate x) (p.signAt x)).val = p.label x :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

theorem signAt_mate (x : α) : p.signAt (p.mate x) = -p.signAt x := by
  apply (m.transport (p.mate x) x).injective
  apply Subtype.ext
  rw [m.transport_inv,p.realizes,← p.reverse]
  have he := p.realizes (p.mate x)
  rwa [p.twice x] at he

def toDiagram : IntervalDiagram α where
  gluingData := ⟨p.mate,p.signAt,circleEquiv.symm p.circles⟩
  valid := ⟨p.twice,fun x h => (p.active x h).elim,fun x _ => p.signAt_mate x⟩
  full := p.active

end Matching

/-- Neither direction discards a transport or a closed component. -/
def matchingEquiv : IntervalDiagram α ≃ Matching m where
  toFun := ofDiagram m
  invFun := Matching.toDiagram
  left_inv f := by
    apply IntervalDiagram.ext
    apply IntervalGluingData.ext
    · rfl
    · funext x
      exact Equiv.symm_apply_apply (m.transport x _) _
    · exact circleEquiv.symm_apply_apply _
  right_inv p := by
    apply Matching.ext
    · rfl
    · exact funext p.realizes
    · exact circleEquiv.apply_symm_apply _

end Wormholes.PinPair.Stable

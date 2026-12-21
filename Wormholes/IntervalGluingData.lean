module

public import Wormholes.PinCircles

/-!
# Gluing two endpoints of a signed interval diagram

During gluing, `mate` pairs the two ends of every surviving interval.
A point already used in a gluing is a fixed point. Under `Valid` the two
directions of an interval have opposite weights and a fixed point has
weight 1. The multiset of circles keeps track of all closed components.
A pair of endpoints to be glued carries a sign specifying the identification.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

/-- In a partial diagram used during gluing, already glued points
are retained as inactive fixed points with unit weight. -/
@[ext] structure IntervalGluingData (α : Type*) where
  mate : α → α
  weight : α → ℤˣ
  closed : Circles

/-- A seam is directed from left to right. Reversing it changes the
transport sign as well as exchanging the two points. -/
@[ext] structure SignedEndpointPair (α : Type*) where
  leftEndpoint : α
  rightEndpoint : α
  gluingSign : ℤˣ

namespace SignedEndpointPair
variable (s t : SignedEndpointPair α)

def flip : SignedEndpointPair α := ⟨s.rightEndpoint,s.leftEndpoint,-s.gluingSign⟩
def Away (x : α) : Prop := x ≠ s.leftEndpoint ∧ x ≠ s.rightEndpoint
def Sep : Prop := s.Away t.leftEndpoint ∧ s.Away t.rightEndpoint

theorem Sep.symm {s t : SignedEndpointPair α} (h : s.Sep t) : t.Sep s :=
  ⟨⟨h.1.1.symm,h.2.1.symm⟩, h.1.2.symm,h.2.2.symm⟩

@[simp] theorem flip_flip : s.flip.flip = s := by simp [flip]
@[simp] theorem flip_away (x : α) : s.flip.Away x ↔ s.Away x := and_comm

end SignedEndpointPair

namespace IntervalGluingData
variable (p : IntervalGluingData α) (s : SignedEndpointPair α)

/-- A matching, with opposite weights on the two directions of an
active edge. -/
structure Valid : Prop where
  inv : Function.Involutive p.mate
  fixed : ∀ x, p.mate x = x → p.weight x = 1
  rev : ∀ x, p.mate x ≠ x → p.weight (p.mate x) = -p.weight x

def CanGlue : Prop := s.leftEndpoint ≠ s.rightEndpoint ∧ p.mate s.leftEndpoint ≠ s.leftEndpoint ∧
    p.mate s.rightEndpoint ≠ s.rightEndpoint

def extra : Circles :=
  if p.mate s.leftEndpoint = s.rightEndpoint then Circles.single (s.gluingSign * p.weight s.rightEndpoint) else 1

/-- Either splice the two remaining ends or close an interval.
Only the two sewn points become inactive. -/
def sew : IntervalGluingData α where
  mate x := if s.Away x then
      if p.mate x = s.leftEndpoint then p.mate s.rightEndpoint else
      if p.mate x = s.rightEndpoint then p.mate s.leftEndpoint else p.mate x
    else x
  weight x := if s.Away x then
      if p.mate x = s.leftEndpoint then p.weight x * s.gluingSign * p.weight s.rightEndpoint else
      if p.mate x = s.rightEndpoint then p.weight x * (-s.gluingSign) * p.weight s.leftEndpoint else p.weight x
    else 1
  closed := p.closed * p.extra s

variable {p s}
theorem Valid.symm (h : p.Valid) {x y : α} (e : p.mate x = y) : p.mate y = x :=
  e ▸ h.inv x

theorem Valid.inj (h : p.Valid) : Function.Injective p.mate := h.inv.injective

end IntervalGluingData

end Wormholes.PinPair

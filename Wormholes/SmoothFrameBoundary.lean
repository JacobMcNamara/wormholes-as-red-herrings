module

public import Wormholes.SmoothFrameTravel

/-!
# Lifts of the boundary points to a two-axis frame cover
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    (hp : IsQuotientCoveringMap π FrameLifts) {B : Set M}

/-- One reference direction on each interval. Its values at paired
outward ends must be opposite. -/
structure Reference {B : Set M} (h : Classified B) where
  side : B → Bool
  opposite : ∀ x, side (h.mate x) = !(side x)

namespace Reference
variable {h : Classified B} (u : Reference h) (m : Ends B)

def standard (h : Classified B) : Reference h := ⟨h.side,h.side_mate⟩

def flags (x : B) : Bool × Bool :=
  (((m.pointData x).negativeNormal ^^ m.input x) ^^ u.side x,(m.pointData x).negativeGauge)

theorem flags_mate (x : B) :
    ((u.flags m x).1 ^^ (u.flags m (h.mate x)).1,
     (u.flags m x).2 ^^ (u.flags m (h.mate x)).2) = m.dirs x (h.mate x) := by
  simp only [flags,u.opposite,Ends.dirs,directions]
  congr 1
  generalize ((m.pointData x).negativeNormal ^^ m.input x) = a
  generalize ((m.pointData (h.mate x)).negativeNormal ^^ m.input (h.mate x)) = b
  cases a <;> cases b <;> cases u.side x <;> rfl

end Reference

/-- A specified lift at each boundary point, recorded relative to the
chosen tangential direction and the chosen auxiliary direction. -/
structure BoundaryLifts {B : Set M} {h : Classified B} (π : E → M) (frameAxes : FrameAxes E)
    (u : Reference h) (m : Ends B) where
  lift : ∀ x : B, π ⁻¹' {x.val}
  axes : ∀ x, frameAxes.axis (lift x).val = u.flags m x

namespace BoundaryLifts
variable {h : Classified B} {frameAxes : FrameAxes E} {u : Reference h} {m : Ends B}

include hp in
theorem exists_boundaryLifts (frameAxes : FrameAxes E) (u : Reference h) (m : Ends B) :
    Nonempty (BoundaryLifts π frameAxes u m) := by
  choose l hl using fun x : B => frameAxes.realizes hp x.val (u.flags m x)
  exact ⟨l,hl⟩

variable (l : BoundaryLifts π frameAxes u m)

theorem qAt_project (x : B) :
    project (h.qAt hp l.lift x) = m.dirs x (h.mate x) := by
  rw [Classified.qAt,frameTransport_project hp _ _ _ frameAxes,l.axes,l.axes,u.flags_mate]

theorem change (k : BoundaryLifts π frameAxes u m) :
    ∃ r : B → ℤˣ, ∀ x, k.lift x = frameRelabel hp (central (r x)) (l.lift x) := by
  have he (x : B) : ∃ s : ℤˣ, k.lift x = frameRelabel hp (central s) (l.lift x) := by
    obtain ⟨q,hq⟩ := hp.exists_toPermFiber_eq (l.lift x) (k.lift x)
    change frameRelabel hp q (l.lift x) = k.lift x at hq
    have e := k.axes x
    rw [← hq,frameRelabel_val,frameAxes.equiv,l.axes] at e
    have ht : project q = (false,false) := by
      generalize project q = p at *
      generalize u.flags m x = z at *
      rcases p with ⟨a,b⟩
      rcases z with ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    obtain ⟨s,hs⟩ := holonomy.surjective ⟨q,ht⟩
    exact ⟨s,by rw [show central s = q from congrArg Subtype.val hs,hq]⟩
  choose r hr using he
  exact ⟨r,hr⟩

end BoundaryLifts

end Wormholes.SmoothOne

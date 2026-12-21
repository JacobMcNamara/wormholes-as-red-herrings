module

public import Wormholes.SmoothSewnCoverAction
public import Wormholes.SmoothGlueTransport

/-!
# Axis and boundary data descend to the sewn covering
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {N E : Type*} [TopologicalSpace N] [TopologicalSpace E] [MulAction FrameLifts E]
    {π : E → M} {B : Set M} {C : Set N} {a b : B}
    {h : Classified B} {k : Classified C} {u : Reference h} {m : Ends B}
    {frameAxes : FrameAxes E} (gluing : Glue B C a b) (hp : IsQuotientCoveringMap π FrameLifts)

theorem Reference.flags_seam (hu : u.side a ≠ u.side b)
    (hm : m.pointData a = m.pointData b) (ho : m.input a = false) (hi : m.input b = true) :
    u.flags m a = u.flags m b := by
  simp only [flags,hm,ho,hi]
  cases ha : u.side a <;> cases hb : u.side b <;> cases (m.pointData b).negativeNormal <;>
    first | rfl | exact (hu (ha.trans hb.symm)).elim

theorem BoundaryLifts.axes_seam (l : BoundaryLifts π frameAxes u m) (c : ℤˣ) (hu : u.side a ≠ u.side b)
    (hm : m.pointData a = m.pointData b) (ho : m.input a = false) (hi : m.input b = true) :
    frameAxes.axis (l.lift a).val = frameAxes.axis (frameRelabel hp (central c) (l.lift b)).val := by
  rw [frameRelabel_val,frameAxes.equiv,project_central,l.axes,l.axes,
    Reference.flags_seam hu hm ho hi]
  simp

namespace Glue
variable (s : π ⁻¹' {a.val}) (t : π ⁻¹' {b.val}) (he : frameAxes.axis s.val = frameAxes.axis t.val)

def sewAxes (he : frameAxes.axis s.val = frameAxes.axis t.val) : FrameAxes (gluing.Sewn hp s t) := by
  have hh (q : FrameLifts) : frameAxes.axis (q • s.val) = frameAxes.axis (q • t.val) := by
    rw [frameAxes.equiv,frameAxes.equiv,he]
  refine ⟨gluing.sewLift hp s t frameAxes.axis hh,gluing.sewLift_continuous hp s t frameAxes.axis hh
    frameAxes.cont,?_⟩
  intro q z
  obtain ⟨x,rfl⟩ := gluing.sewMap_surjective hp s t z
  exact frameAxes.equiv q x

@[simp] theorem sewAxes_map (z : E) :
    (gluing.sewAxes hp s t he).axis (gluing.sewMap hp s t z) = frameAxes.axis z := rfl

def kept (m : Ends B) : Ends C := ⟨m.pointData ∘ gluing.boundaryEmbedding,m.input ∘ gluing.boundaryEmbedding⟩

def glueBoundaryLifts (he : frameAxes.axis s.val = frameAxes.axis t.val) (l : BoundaryLifts π frameAxes u m)
    (v : Reference k) (hv : ∀ x, v.side x = u.side (gluing.boundaryEmbedding x)) :
    BoundaryLifts (gluing.sewProj hp s t) (gluing.sewAxes hp s t he) v (gluing.kept m) where
  lift x := ⟨gluing.sewMap hp s t (l.lift (gluing.boundaryEmbedding x)).val,
    (congrArg gluing.quotientMap (l.lift (gluing.boundaryEmbedding x)).property).trans (gluing.boundary x)⟩
  axes x := by
    rw [gluing.sewAxes_map,l.axes]
    simp [Reference.flags,kept,hv]

end Glue

end Wormholes.SmoothOne

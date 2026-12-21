module

public import Wormholes.SmoothGluePartsTopology
public import Wormholes.SmoothFrameBoundary

/-! # Changing the reference direction without changing the boundary lifts -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable
open scoped Classical

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction FrameLifts E] {π : E → M} {B : Set M} {h : Classified B}

namespace Reference

/-- Reverse the reference on any union of components selected by a continuous Boolean. -/
def changeRef (u : Reference h) (c : M → Bool) (hc : Continuous c) : Reference h where
  side x := u.side x ^^ c x.val
  opposite x := by
    have he : c (h.mate x).val = c x.val :=
      hc.image_eq_of_connectedComponent_eq _ _ (connectedComponent_eq (h.mate_mem x)).symm
    rw [u.opposite,he]
    cases u.side x <;> cases c x.val <;> rfl

@[simp] theorem changeRef_side (u : Reference h) (c : M → Bool) (hc : Continuous c) (x : B) :
    (u.changeRef c hc).side x = (u.side x ^^ c x.val) := rfl

theorem changeRef_flags (u : Reference h) (c : M → Bool) (hc : Continuous c)
    (m : PinPair.Stable.Ends B) (x : B) :
    (u.changeRef c hc).flags m x = ((u.flags m x).1 ^^ c x.val,(u.flags m x).2) := by
  simp only [flags,changeRef_side,Bool.xor_assoc]

end Reference

namespace FrameAxes

/-- Reverse the first frame axis over the selected components of the base. -/
def changeRef (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes : FrameAxes E)
    (c : M → Bool) (hc : Continuous c) : FrameAxes E where
  axis z := ((frameAxes.axis z).1 ^^ c (π z),(frameAxes.axis z).2)
  cont := by
    have hx : Continuous (fun p : Bool × Bool => p.1 ^^ p.2) := continuous_of_discreteTopology
    exact (hx.comp (frameAxes.cont.fst.prodMk (hc.comp hp.continuous))).prodMk frameAxes.cont.snd
  equiv q z := by
    rw [frameAxes.equiv,hp.map_smul]
    simp only [Bool.xor_assoc]

@[simp] theorem changeRef_axis (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes : FrameAxes E)
    (c : M → Bool) (hc : Continuous c) (z : E) :
    (frameAxes.changeRef hp c hc).axis z = ((frameAxes.axis z).1 ^^ c (π z),(frameAxes.axis z).2) := rfl

end FrameAxes

namespace BoundaryLifts

variable {frameAxes : FrameAxes E} {u : Reference h} {m : PinPair.Stable.Ends B}

/-- Change the reference and frame axes together, keeping every chosen lift. -/
def changeRef (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)
    (c : M → Bool) (hc : Continuous c) :
    BoundaryLifts π (frameAxes.changeRef hp c hc) (u.changeRef c hc) m where
  lift := l.lift
  axes x := by
    rw [FrameAxes.changeRef_axis,l.axes,Reference.changeRef_flags,
      show π (l.lift x).val = x.val from (l.lift x).property]

@[simp] theorem changeRef_lift (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)
    (c : M → Bool) (hc : Continuous c) : (l.changeRef hp c hc).lift = l.lift := rfl

/-- Any two distinct boundary points can be given opposite reference directions
without changing the covering or any of the chosen boundary lifts. -/
theorem compatible [Finite (ConnectedComponents M)]
    (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m) (a b : B) (hne : a ≠ b) :
    ∃ (u' : Reference h) (frameAxes' : FrameAxes E), u'.side a ≠ u'.side b ∧
      ∃ l' : BoundaryLifts π frameAxes' u' m, l'.lift = l.lift := by
  by_cases hs : u.side a ≠ u.side b
  · exact ⟨u,frameAxes,hs,l,rfl⟩
  have hs : u.side a = u.side b := not_not.mp hs
  have ha : a.val ∉ connectedComponent b.val := by
    intro ha
    have hm : h.mate b = a := (h.mate_iff b a).mpr ⟨hne,ha⟩
    have he := u.opposite b
    rw [hm,hs] at he
    cases hb : u.side b <;> simp [hb] at he
  let c := (connectedComponent b.val).boolIndicator
  have hc : Continuous c :=
    (continuous_boolIndicator_iff_isClopen _).mpr (isClopen_component_of_finite b.val)
  refine ⟨u.changeRef c hc,frameAxes.changeRef hp c hc,?_,l.changeRef hp c hc,rfl⟩
  have hca : c a.val = false := (Set.notMem_iff_boolIndicator _ _).mp ha
  have hcb : c b.val = true := (Set.mem_iff_boolIndicator _ _).mp mem_connectedComponent
  simp only [Reference.changeRef_side,hca,hcb,hs]
  cases u.side b <;> decide

end BoundaryLifts

end Wormholes.SmoothOne

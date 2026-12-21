module

public import Wormholes.SmoothEncoding
public import Wormholes.SmoothFrameLoop
public import Wormholes.SmoothLoopTransport

/-!
# The closed labels in the diagram are actual covering holonomies
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

namespace ClosedPart
variable {E : Type*} [TopologicalSpace E] {π : E → M} {B : Set M}
    [T2Space M] (c : ClosedPart B)

theorem code_sign [MulAction ℤˣ E] (hp : IsQuotientCoveringMap π ℤˣ)
    (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left,a.right})
    (he : c.points = Set.range a.path ∪ Set.range b.path)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    code π c = a.loopSign hp b hab hba s t := by
  apply code_eq
  rw [he,a.loopSign_eq_one_iff hp b hab hba hi s t]

variable [MulAction FrameLifts E] (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes : FrameAxes E)

include frameAxes in
theorem code_frame (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left,a.right})
    (he : c.points = Set.range a.path ∪ Set.range b.path) (s : π ⁻¹' {a.left}) :
    central (code π c) = frameTransport hp (a.loopPath b hab hba) s s := by
  have ht := a.frameTransport_loop_eq_one_iff hp b hab hba hi s
  rw [← he] at ht
  by_cases hs : HasSection π c.points
  · rw [(code_one_iff π c).mpr hs,central_one,ht.mpr hs]
  · rw [code,ite_eq_right hs,central_neg_one]
    exact ((frameTransport_loop hp (a.loopPath b hab hba) s frameAxes).resolve_left
      (fun h => hs (ht.mp h))).symm

include frameAxes in
theorem realized (h : Classified B) :
    ∃ a b : ChartArc M, ∃ hab : a.right = b.left, ∃ hba : b.right = a.left,
      Set.range a.path ∩ Set.range b.path = {a.left,a.right} ∧
      c.points = Set.range a.path ∪ Set.range b.path ∧
      ∀ s : π ⁻¹' {a.left}, central (code π c) =
        frameTransport hp (a.loopPath b hab hba) s s := by
  obtain ⟨a,b,hab,hba,hi,he,_⟩ := c.is_loop h
  exact ⟨a,b,hab,hba,hi,he,c.code_frame hp frameAxes a b hab hba hi he⟩

end ClosedPart

namespace BoundaryLifts.Encodes
variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    {hp : IsQuotientCoveringMap π FrameLifts} {B : Set M} {h : Classified B} {frameAxes : FrameAxes E}
    {u : Reference h} {m : Ends B} {l : BoundaryLifts π frameAxes u m} [Finite (ClosedPart B)]
    {f : IntervalDiagram B} (hf : Encodes hp l f)

include hf

theorem circle_count :
    (circleEquiv f.gluingData.closed).card = Nat.card (ClosedPart B) := by
  rw [hf.closed]
  exact frameCircles_card _ _

theorem circle_mem (q : Holonomy) :
    q ∈ circleEquiv f.gluingData.closed ↔ ∃ c : ClosedPart B, central (ClosedPart.code π c) = q.val := by
  rw [hf.closed]
  refine (frameCircles_mem _ _ q).trans ?_
  exact exists_congr (fun _ => Subtype.ext_iff)

end BoundaryLifts.Encodes

end Wormholes.SmoothOne

module

public import Wormholes.SmoothDiagram

/-!
# Exact diagram coordinates for marked coverings of compact one-manifolds
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    (hp : IsQuotientCoveringMap π FrameLifts) {B : Set M}

namespace BoundaryLifts
variable {h : Classified B} {frameAxes : FrameAxes E} {u : Reference h} {m : Ends B}
    (l : BoundaryLifts π frameAxes u m)

section
variable [Finite (ClosedPart B)]

/-- The endpoint condition uses every connecting path. No chart choices
or choices of endpoints around a closed component enter the predicate. -/
structure Encodes (hp : IsQuotientCoveringMap π FrameLifts) (l : BoundaryLifts π frameAxes u m)
    (f : IntervalDiagram B) : Prop where
  endpoints : ∀ x y : B, f.gluingData.mate x = y ↔ y ≠ x ∧ y.val ∈ connectedComponent x.val
  lift : ∀ (x : B) (γ : Path x.val (h.mate x).val),
    strand (m.pointData x) (m.pointData (h.mate x)) (m.input x) (m.input (h.mate x)) (f.gluingData.weight x) =
      frameTransport hp γ (l.lift x) (l.lift (h.mate x))
  closed : f.gluingData.closed = closedCodes B π

theorem encodes : Encodes hp l (l.diagram hp) :=
  ⟨l.diagram_mate hp,l.diagram_label hp,l.diagram_closed hp⟩

theorem exists_unique : ∃! f : IntervalDiagram B, Encodes hp l f := by
  refine ⟨l.diagram hp,l.encodes hp,?_⟩
  intro f hf
  refine l.unique hp f ?_ (fun x => hf.lift x (h.travel x)) hf.closed
  funext x
  exact (hf.endpoints _ _).mpr ⟨h.mate_ne x,h.mate_mem x⟩

end
end BoundaryLifts

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M]

/-- For a marked principal frame covering of a compact C¹ one-manifold
there is a unique diagram with the computed boundary transports and
closed components. There are no further classification hypotheses. -/
theorem encoding {frameAxes : FrameAxes E} {u : Reference (classified M)}
    {m : Ends ((𝓡∂ 1).boundary M)} (l : BoundaryLifts π frameAxes u m) :
    let := finite_closed_parts ((𝓡∂ 1).boundary M)
    ∃! f : IntervalDiagram ((𝓡∂ 1).boundary M), BoundaryLifts.Encodes hp l f := by
  let := finite_closed_parts ((𝓡∂ 1).boundary M)
  exact l.exists_unique hp

include hp in
theorem boundaryLifts_exist (frameAxes : FrameAxes E) (m : Ends ((𝓡∂ 1).boundary M)) :
    ∃ u : Reference (classified M), Nonempty (BoundaryLifts π frameAxes u m) :=
  ⟨Reference.standard _,BoundaryLifts.exists_boundaryLifts hp _ _ _⟩

end Wormholes.SmoothOne

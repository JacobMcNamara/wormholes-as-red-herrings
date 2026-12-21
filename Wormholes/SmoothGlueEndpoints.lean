module

public import Wormholes.SmoothGlueTransport
public import Wormholes.SmoothGlueMate
public import Wormholes.StabilizedSewing

/-!
# Endpoint and transport equations for a geometric gluing
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open SignModel PinPoint.Stable PinPair PinPair.Stable

variable {N E H : Type*} [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → N}
    (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    {B : Set M} {C : Set N} {h : Classified B} {k : Classified C}
    {frameAxes : FrameAxes E} {frameAxes' : FrameAxes H} {u : Reference h} {v : Reference k}
    {m : Ends B} {n : Ends C} {a b : B} {c : ℤˣ}
    {gluing : Glue B C a b} {l : BoundaryLifts π frameAxes u m} {t : BoundaryLifts ρ frameAxes' v n}

namespace LiftGlue
variable (L : LiftGlue gluing l t c)

variable [Finite (ClosedPart B)] [Finite (ClosedPart C)]

theorem labels :
    (ofDiagram m (l.diagram hp)).label = h.qAt hp l.lift := by
  exact congrArg Matching.label (l.represents hp)

include L in
theorem pad_eq_of_closed (hc : (t.diagram hq).gluingData.closed =
    (l.diagram hp).gluingData.closed * (l.diagram hp).gluingData.extra ⟨a,b,c⟩) :
    (t.diagram hq).gluingData.pad gluing.boundaryEmbedding = (l.diagram hp).gluingData.sew ⟨a,b,c⟩ := by
  refine sew_eq_of_labels m n _ _ gluing.boundaryEmbedding a b c gluing.keep L.port L.out L.incoming
    L.pointData L.input
    ?_ ?_ ?_ hc
  · intro x hx
    change h.mate (gluing.boundaryEmbedding x) = a at hx
    have hm := gluing.mate_left h k x hx
    refine ⟨hm,?_⟩
    rw [labels hq,labels hp]
    exact L.partialTranspose hp hq x b (by rw [hx]; exact gluing.seam) (by rw [hx]; exact L.seam) hm
  · intro x hx
    change h.mate (gluing.boundaryEmbedding x) = b at hx
    have hm := gluing.mate_right h k x hx
    refine ⟨hm,?_⟩
    rw [labels hq,labels hp]
    exact L.partialTranspose hp hq x a (by rw [hx]; exact gluing.seam.symm) (by rw [hx]; exact L.seam_rev) hm
  · intro x hl hr
    have hm := gluing.mate_other h k x hl hr
    refine ⟨hm,?_⟩
    rw [labels hq,labels hp]
    exact L.same_path hp hq x hm

end LiftGlue

end Wormholes.SmoothOne

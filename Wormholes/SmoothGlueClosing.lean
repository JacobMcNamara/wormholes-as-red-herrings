module

public import Wormholes.SmoothGlueTransport

/-!
# Holonomy of an interval closed by a signed identification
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

def start : ρ ⁻¹' {gluing.quotientMap b.val} :=
  ⟨L.liftMap (l.lift b).val,(L.base _).trans (congrArg gluing.quotientMap (l.lift b).property)⟩

theorem closure_transport (hm : h.mate b = a)
    (δ : Path (gluing.quotientMap b.val) (gluing.quotientMap b.val)) (hd : gluing.quotientMap ∘ (h.travel b) =
      δ) :
    frameTransport hq δ L.start L.start = central c * h.qAt hp l.lift b := by
  have ht : L.start.val = central c • L.liftMap (l.lift (h.mate b)).val := by
    rw [hm]
    exact L.seam_rev
  have hs : L.start.val = (1 : FrameLifts) • L.liftMap (l.lift b).val := by rw [one_smul]; rfl
  exact (frameTransport_natural_relabel hp hq gluing.quotientMap L.liftMap L.cont L.equiv L.base
    (h.travel b) δ hd (l.lift b) _ _ _ _ _ hs ht).trans (by rw [inv_one,mul_one]; rfl)

variable [Finite (ClosedPart B)]

include L in
theorem closure_label (hm : h.mate b = a) :
    h.qAt hp l.lift b = central ((l.diagram hp).gluingData.weight b) := by
  have he := l.diagram_label hp b (h.travel b)
  change _ = h.qAt hp l.lift b at he
  rw [hm,L.port,L.incoming,L.out,strand_circle] at he
  exact he.symm

theorem closure_holonomy (hm : h.mate b = a)
    (δ : Path (gluing.quotientMap b.val) (gluing.quotientMap b.val)) (hd : gluing.quotientMap ∘ (h.travel b) =
      δ) :
    frameTransport hq δ L.start L.start = central (c * (l.diagram hp).gluingData.weight b) := by
  rw [L.closure_transport hp hq hm δ hd,L.closure_label hp hm,central_mul]

end LiftGlue

end Wormholes.SmoothOne

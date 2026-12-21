module

public import Wormholes.SmoothEncoding
public import Wormholes.SmoothFrameMap
public import Wormholes.StabilizedReindex

/-!
# Naturality of the label at a marked boundary point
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
    {m : Ends B} {n : Ends C} (l : BoundaryLifts π frameAxes u m) (t : BoundaryLifts ρ frameAxes' v n)

namespace BoundaryLifts

/-- The image of a path in the interval is allowed to have any parametrization. -/
theorem map_qAt (f : M → N) (g : E → H) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z) (hπ : ∀ z, ρ (g z) = f (π z))
    (e : B → C) (hb : ∀ x, (e x).val = f x.val) (x : B)
    (hm : k.mate (e x) = e (h.mate x)) (r : B → FrameLifts)
    (hl : ∀ y, (t.lift (e y)).val = r y • g (l.lift y).val) :
    k.qAt hq t.lift (e x) =
      r (h.mate x) * h.qAt hp l.lift x * (r x)⁻¹ := by
  let γ := h.travel x
  let δ : Path (e x).val (k.mate (e x)).val :=
    (γ.map hf).cast (hb x) ((congrArg Subtype.val hm).trans (hb (h.mate x)))
  rw [k.qAt_eq hq _ _ δ]
  apply frameTransport_natural_relabel hp hq f g hg he hπ γ δ rfl
  · exact hl x
  · rw [hm]
    exact hl _

theorem map_qAt_withPositiveSigns (f : M → N) (g : E → H) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z) (hπ : ∀ z, ρ (g z) = f (π z))
    (e : B → C) (hb : ∀ x, (e x).val = f x.val) (x : B)
    (hm : k.mate (e x) = e (h.mate x))
    (hl : ∀ y, (t.lift (e y)).val = g (l.lift y).val) :
    k.qAt hq t.lift (e x) = h.qAt hp l.lift x := by
  simpa using l.map_qAt hp hq t f g hf hg he hπ e hb x hm (fun _ => 1)
    (by intro y; simp [hl])

variable [Finite (ClosedPart B)] [Finite (ClosedPart C)]

theorem diagram_weight (e : B → C) (x : B) (hm : k.mate (e x) = e (h.mate x))
    (hl : k.qAt hq t.lift (e x) = h.qAt hp l.lift x)
    (ha : ∀ y, n.pointData (e y) = m.pointData y)
    (hi : ∀ y, n.input (e y) = m.input y) :
    (t.diagram hq).gluingData.weight (e x) = (l.diagram hp).gluingData.weight x := by
  have ht := t.diagram_label hq (e x) (k.travel _)
  change _ = k.qAt hq t.lift (e x) at ht
  rw [hm,ha,ha,hi,hi,hl] at ht
  exact strand_injective _ _ _ _ (ht.trans (l.diagram_label hp x (h.travel x)).symm)

end BoundaryLifts

end Wormholes.SmoothOne

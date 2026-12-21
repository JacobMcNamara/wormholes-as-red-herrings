module

public import Wormholes.SmoothEndpointMap
public import Wormholes.SmoothClosedFunctor
public import Wormholes.SmoothNaturality

/-!
# Invariance under equivariant homeomorphisms of marked coverings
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

variable [Finite (ClosedPart B)] [Finite (ClosedPart C)]
    (f : M ≃ₜ N) (g : E ≃ₜ H) (hb : f '' B = C)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z) (hπ : ∀ z, ρ (g z) = f (π z))

include hπ hb in
omit [MulAction FrameLifts E] [MulAction FrameLifts H] in
theorem closedCodes_map :
    closedCodes C ρ = closedCodes B π := by
  apply closedCodes_congr (closedEquiv f hb)
  intro c
  rw [← closedEquiv_points f hb c]
  exact hasSection_image_iff f g hπ _

namespace BoundaryLifts
include he hπ hb

theorem map_diagram
    (ha : ∀ y, n.pointData (boundaryEquiv f hb y) = m.pointData y)
    (hi : ∀ y, n.input (boundaryEquiv f hb y) = m.input y)
    (hl : ∀ y, (t.lift (boundaryEquiv f hb y)).val = g (l.lift y).val) :
    t.diagram hq = (l.diagram hp).transport (Signed.withPositiveSigns (boundaryEquiv f hb)) := by
  apply withPositiveSigns_ext
  · intro x
    exact (boundaryEquiv_mate h k f hb x).symm
  · intro x
    have hm := (boundaryEquiv_mate h k f hb x).symm
    exact l.diagram_weight hp hq t _ x hm
      (l.map_qAt_withPositiveSigns hp hq t f g f.continuous g.continuous he hπ
        (boundaryEquiv f hb) (fun _ => rfl) x hm hl) ha hi
  · rw [l.diagram_closed hp,t.diagram_closed hq,closedCodes_map f g hb hπ]

theorem signed_map_diagram (w : B → ℤˣ)
    (hi : ∀ y, n.input (boundaryEquiv f hb y) = m.input y)
    (hl : ∀ y, (t.lift (boundaryEquiv f hb y)).val =
      atChange ⟨boundaryEquiv f hb,w⟩ m n y • g (l.lift y).val) :
    t.diagram hq = (l.diagram hp).transport ⟨boundaryEquiv f hb,w⟩ := by
  let d : Signed B C := ⟨boundaryEquiv f hb,w⟩
  apply ofDiagram_ext (m := m) (n := n) d _ _ hi
  · intro x
    exact (boundaryEquiv_mate h k f hb x).symm
  · intro x
    change (matchingEquiv n (t.diagram hq)).label (d.pointEquiv x) =
      atChange d m n (h.mate x) * (matchingEquiv m (l.diagram hp)).label x *
        (atChange d m n x)⁻¹
    rw [t.represents,l.represents]
    exact l.map_qAt hp hq t f g f.continuous g.continuous he hπ d.pointEquiv (fun _ => rfl)
      x (boundaryEquiv_mate h k f hb x).symm (atChange d m n) hl
  · rw [l.diagram_closed hp,t.diagram_closed hq,closedCodes_map f g hb hπ]

end BoundaryLifts

end Wormholes.SmoothOne

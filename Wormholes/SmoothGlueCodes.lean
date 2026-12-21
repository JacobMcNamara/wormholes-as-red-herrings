module

public import Wormholes.SmoothGlueInventory
public import Wormholes.SmoothGlueClosing
public import Wormholes.SmoothGlueCover

/-!
# Effect of one boundary identification on closed holonomies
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

variable [CompactSpace M] [T2Space N]

include L hp hq

theorem unaffected (d : ClosedPart B) (z : ClosedPart C) (he : z.points = gluing.quotientMap '' d.points) :
    ClosedPart.code ρ z = ClosedPart.code π d := by
  apply ClosedPart.code_congr
  rw [he]
  exact gluing.section_image_iff hp hq L.liftMap L.cont L.equiv L.base d

variable [Finite (ClosedPart B)] [Finite (ClosedPart C)]

theorem no_extra (e : ClosedPart B ≃ ClosedPart C)
    (he : ∀ d, (e d).points = gluing.quotientMap '' d.points) : closedCodes C ρ = closedCodes B π := by
  exact Inventory.tally_equiv e (ClosedPart.code π) (ClosedPart.code ρ)
    (fun d => L.unaffected hp hq d _ (he d))

theorem one_extra (e : Option (ClosedPart B) ≃ ClosedPart C)
    (he : ∀ d, (e (some d)).points = gluing.quotientMap '' d.points)
    (hz : (e none).points = gluing.quotientMap '' connectedComponent b.val)
    (hm : h.mate b = a)
    (δ : Path (gluing.quotientMap b.val) (gluing.quotientMap b.val)) (hd : gluing.quotientMap ∘ (h.travel b) = δ)
    (hs : frameTransport hq δ L.start L.start = 1 ↔
      HasSection ρ (gluing.quotientMap '' connectedComponent b.val)) :
    closedCodes C ρ = closedCodes B π * Circles.single (c * (l.diagram hp).gluingData.weight b) := by
  apply Inventory.tally_extra e (ClosedPart.code π) (ClosedPart.code ρ)
    (c * (l.diagram hp).gluingData.weight b)
  · exact fun d => L.unaffected hp hq d _ (he d)
  apply ClosedPart.code_eq
  rw [hz,← hs,L.closure_holonomy hp hq hm δ hd]
  exact ⟨fun h => by rw [h,central_one],fun h => central_injective (h.trans central_one.symm)⟩

end LiftGlue

end Wormholes.SmoothOne

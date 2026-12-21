module

public import Wormholes.SmoothSewnAxes

/-!
# Gluing the boundary lifts with a prescribed central twist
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

namespace Glue

variable {frameAxes₀ : FrameAxes E} {u₀ : Reference h}

def makeLiftGlue (l₀ : BoundaryLifts π frameAxes₀ u₀ m) (l : BoundaryLifts π frameAxes u m) (e : l.lift =
    l₀.lift)
    (c : ℤˣ) (hu : u.side a ≠ u.side b) (hm : m.pointData a = m.pointData b)
    (ho : m.input a = false) (hi : m.input b = true)
    (v : Reference k) (hv : ∀ x, v.side x = u.side (gluing.boundaryEmbedding x)) :
    LiftGlue gluing l₀ (gluing.glueBoundaryLifts hp (l.lift a) (frameRelabel hp (central c) (l.lift b))
      (l.axes_seam hp c hu hm ho hi) l v hv) c where
  liftMap := gluing.sewMap hp (l.lift a) (frameRelabel hp (central c) (l.lift b))
  cont := gluing.sewMap_continuous hp _ _
  equiv := gluing.sewMap_equiv hp _ _
  base := gluing.sewProj_map hp _ _
  seam := by
    rw [← e]
    exact gluing.sewMap_seam hp _ _
  lift x := by rw [← e]; rfl
  port := hm
  out := ho
  incoming := hi
  pointData _ := rfl
  input _ := rfl

end Glue

end Wormholes.SmoothOne

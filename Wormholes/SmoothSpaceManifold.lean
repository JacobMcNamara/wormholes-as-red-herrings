module

public import Wormholes.SmoothSpace

/-!
# Compact marked spaces from C¹ one-manifolds with boundary

The boundary and the component decomposition come from the half-space
charts. The frame covering, its axes, the boundary lifts and their
names are supplied independently.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Space

open PinPoint.Stable PinPair PinPair.Stable
open scoped Manifold

universe u v w

variable (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M]
    {E : Type v} [TopologicalSpace E] [MulAction FrameLifts E] {α : Type w}
    (π : E → M) (hp : IsQuotientCoveringMap π FrameLifts) (frameAxes : FrameAxes E)
    (m : Ends ((𝓡∂ 1).boundary M)) (u : Reference (classified M)) (l : BoundaryLifts π frameAxes u m)
    (names : ((𝓡∂ 1).boundary M) ↪ α)

/-- Package an actual compact Hausdorff C¹ one-manifold with its marked principal cover. -/
def ofManifold : Space.{u,v,w} α where
  base := M
  components := finite_connectedComponents M
  boundary := (𝓡∂ 1).boundary M
  finite := boundary_finite M
  shape := classified M
  ref := u
  ends := m
  total := E
  π := π
  cover := hp
  axes := frameAxes
  boundaryLifts := l
  names := names

attribute [local instance] finite_connectedComponents

theorem ofManifold_gluingData :
    (ofManifold M π hp frameAxes m u l names).gluingData = (l.diagram hp).gluingData.pad names := rfl

theorem ofManifold_amplitude :
    (ofManifold M π hp frameAxes m u l names).amplitude = value ((𝓡∂ 1).boundary M) π := rfl

theorem ofManifold_closed :
    (ofManifold M π hp frameAxes m u l names).gluingData.closed = closedCodes ((𝓡∂ 1).boundary M) π :=
  l.diagram_closed hp

theorem ofManifold_mate (x y : (𝓡∂ 1).boundary M) :
    (ofManifold M π hp frameAxes m u l names).gluingData.mate (names x) = names y ↔
      y ≠ x ∧ y.val ∈ connectedComponent x.val := by
  rw [ofManifold_gluingData, IntervalGluingData.pad_mate, names.injective.eq_iff, l.diagram_mate hp]

/-- The sign recorded under a boundary name realizes transport along any
path to the other boundary point of its interval component. -/
theorem ofManifold_label (x : (𝓡∂ 1).boundary M) (γ : Path x.val ((classified M).mate x).val) :
    strand (m.pointData x) (m.pointData ((classified M).mate x))
      (m.input x) (m.input ((classified M).mate x))
      ((ofManifold M π hp frameAxes m u l names).gluingData.weight (names x)) =
    frameTransport hp γ (l.lift x) (l.lift ((classified M).mate x)) := by
  rw [ofManifold_gluingData, IntervalGluingData.pad_weight, l.diagram_label hp x γ]

variable {N H : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) 1 N] [CompactSpace N]
    [TopologicalSpace H] [MulAction FrameLifts H] {ρ : H → N}
    {frameAxes' : FrameAxes H} {n : Ends ((𝓡∂ 1).boundary N)} {v : Reference (classified N)}
    {t : BoundaryLifts ρ frameAxes' v n}
    {a b : (𝓡∂ 1).boundary M} {c : ℤˣ}
    {gluing : Glue ((𝓡∂ 1).boundary M) ((𝓡∂ 1).boundary N) a b}

/-- The same ambient names can be retained across a lifted gluing. The two
glued names become inactive and all surviving names are carried by `gluing.boundaryEmbedding`. -/
theorem ofManifold_gluing (hq : IsQuotientCoveringMap ρ FrameLifts) (L : LiftGlue gluing l t c) :
    (ofManifold N ρ hq frameAxes' n v t (gluing.boundaryEmbedding.trans names)).gluingData =
      (ofManifold M π hp frameAxes m u l names).gluingData.sew ⟨names a, names b, c⟩ := by
  rw [ofManifold_gluingData, ofManifold_gluingData, ← IntervalGluingData.pad_comp, L.gluing hp hq,
    IntervalGluingData.pad_sew]
  rfl

end Wormholes.SmoothOne.Space

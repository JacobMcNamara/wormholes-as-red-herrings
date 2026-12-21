module

public import Wormholes.SmoothGaugeLoop
public import Wormholes.SmoothGaugeSegment
public import Wormholes.SmoothGaugeGlobal
public import Wormholes.SmoothCoverClasses

/-!
# Transport data classify marked covers up to isomorphism over a fixed base
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

namespace CoverWithBoundaryLifts

variable {X : CoverWithBoundaryLifts.{v} u m} {Y : CoverWithBoundaryLifts.{w} u m}

variable [CompactSpace M] [T2Space M] [Finite (ConnectedComponents M)]

theorem isomorphic_of_coordinates (he : X.coordinates = Y.coordinates) :
    X.Isomorphic Y := by
  apply gauge_global X.cover Y.cover (frameAxes₁ := X.axes) (frameAxes₂ := Y.axes)
    (fun x => (X.boundaryLifts.lift x).val) (fun x => (Y.boundaryLifts.lift x).val)
  intro z
  by_cases hc : Disjoint (connectedComponent z) B
  · let c : ClosedPart B := ⟨ConnectedComponents.mk z,by rwa [part_mk]⟩
    have e : c.points = connectedComponent z := part_mk z
    have hn := c.gauge X.cover Y.cover X.axes Y.axes h (congrFun (congrArg Prod.snd he) c)
    rw [e] at hn
    obtain ⟨g⟩ := hn
    refine ⟨g,fun y hy => ?_⟩
    have hy' : y.val ∈ connectedComponent z := (X.boundaryLifts.lift y).property ▸ hy
    exact (disjoint_left.mp hc hy' y.property).elim
  · obtain ⟨x,hx,hb⟩ := Set.not_disjoint_iff.mp hc
    rw [connectedComponent_eq hx]
    exact h.segment_gauge X.cover Y.cover X.boundaryLifts Y.boundaryLifts (congrArg Prod.fst he) ⟨x,hb⟩

theorem isomorphic_iff :
    X.Isomorphic Y ↔ X.coordinates = Y.coordinates :=
  ⟨Isomorphic.coordinates_eq,isomorphic_of_coordinates⟩

theorem class_eq_iff {X Y : CoverWithBoundaryLifts.{v} u m} :
    X.toClass = Y.toClass ↔ X.Isomorphic Y :=
  class_eq.trans isomorphic_iff.symm

end CoverWithBoundaryLifts

end Wormholes.SmoothOne

module

public import Wormholes.SmoothFamilyWithBoundaryLifts

/-!
# Passing to the isomorphism class before evaluation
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

variable [Finite (ClosedPart B)]

theorem diagram_eq (he : X.coordinates = Y.coordinates) :
    X.boundaryLifts.diagram X.cover = Y.boundaryLifts.diagram Y.cover := by
  apply Y.boundaryLifts.unique Y.cover _ rfl
  · intro x
    exact (X.boundaryLifts.diagram_label X.cover x (h.travel x)).trans
      (congrFun (congrArg Prod.fst he) x)
  · rw [X.boundaryLifts.diagram_closed,closedCodes,closedCodes]
    exact congrArg (fun f => Multiplicative.ofAdd (Set.finite_univ.toFinset.val.map f))
      (congrArg Prod.snd he)

def diagram : Classes.{v} u m → IntervalDiagram B :=
  Quotient.lift (fun X => X.boundaryLifts.diagram X.cover)
    (fun _ _ he => diagram_eq he)

@[simp] theorem diagram_toClass (X : CoverWithBoundaryLifts u m) :
    diagram X.toClass = X.boundaryLifts.diagram X.cover := rfl

def amplitude (x : Classes.{v} u m) : ℂ := Circles.ζ (diagram x).gluingData.closed

@[simp] theorem amplitude_toClass (X : CoverWithBoundaryLifts u m) :
    amplitude X.toClass = value B X.π := by
  rw [amplitude,diagram_toClass,X.boundaryLifts.diagram_closed]
  rfl

theorem continuous_amplitude : Continuous (amplitude (u := u) (m := m) : Classes.{v} u m → ℂ) :=
  continuous_of_discreteTopology

end CoverWithBoundaryLifts

theorem FamilyWithBoundaryLifts.locallyConstant_diagram {T : Type*} [TopologicalSpace T]
    [T2Space M] [Finite B] [Finite (ClosedPart B)] (A : FamilyWithBoundaryLifts T u m) :
    IsLocallyConstant (fun t => (A.fiber t).boundaryLifts.diagram (A.fiber t).cover) :=
  A.locallyConstant.comp CoverWithBoundaryLifts.diagram

end Wormholes.SmoothOne

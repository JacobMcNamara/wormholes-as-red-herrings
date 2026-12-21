module

public import Wormholes.SmoothCoverClasses
public import Wormholes.SmoothFamilyTransport
public import Wormholes.SmoothFamilyCircle

/-!
# A family of principal covers with continuous boundary lifts has locally constant coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

variable {T : Type*} [TopologicalSpace T]

/-- A bundle over the product of the parameter and the fixed base, with
lifted boundary points varying continuously in the parameter. -/
structure FamilyWithBoundaryLifts (T : Type*) [TopologicalSpace T] {h : Classified B}
    (u : Reference h) (m : Ends B) where
  total : Type v
  [top : TopologicalSpace total]
  [act : MulAction FrameLifts total]
  π : total → T × M
  cover : IsQuotientCoveringMap π FrameLifts
  axes : FrameAxes total
  lift : ∀ (t : T) (x : B), slice π t ⁻¹' {x.val}
  cont : ∀ x, Continuous (fun t => (lift t x).val.val)
  flags : ∀ t x, axes.axis (lift t x).val.val = u.flags m x

namespace FamilyWithBoundaryLifts

attribute [instance] top act

variable (A : FamilyWithBoundaryLifts.{v} T u m)

def fiber (t : T) : CoverWithBoundaryLifts.{v} u m :=
  letI := sliceAction A.cover t
  { total := {z : A.total // (A.π z).1 = t}
    π := slice A.π t
    cover := slice_cover A.cover t
    axes := A.axes.slice A.cover t
    boundaryLifts := ⟨A.lift t,A.flags t⟩ }

variable [T2Space M] [Finite (ClosedPart B)]

theorem component_codes :
    IsLocallyConstant (fun t => ClosedPart.code (B := B) (slice A.π t)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  refine Filter.Eventually.mono (Filter.eventually_all.mpr ?_) (fun _ he => funext he)
  intro c
  have hj := clopen_loop_sections A.cover (c.is_loop h)
  by_cases hc : HasSection (slice A.π t) c.points
  · filter_upwards [hj.isOpen.mem_nhds hc] with t' ht'
    exact c.code_congr c (iff_of_true hc ht')
  · filter_upwards [hj.isClosed.isOpen_compl.mem_nhds hc] with t' ht'
    exact c.code_congr c (iff_of_false hc ht')

variable [Finite B]

theorem coordinates :
    IsLocallyConstant (fun t => (A.fiber t).coordinates) :=
  (locallyConstant_qAt A.cover h A.lift A.cont).prodMk A.component_codes

theorem locallyConstant :
    IsLocallyConstant (fun t => (A.fiber t).toClass) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  filter_upwards [A.coordinates.eventually_eq t] with t' he
  exact CoverWithBoundaryLifts.class_eq.mpr he

theorem continuous : Continuous (fun t => (A.fiber t).toClass) := A.locallyConstant.continuous

end FamilyWithBoundaryLifts

end Wormholes.SmoothOne

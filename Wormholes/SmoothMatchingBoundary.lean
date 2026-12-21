module

public import Wormholes.SmoothFits
public import Wormholes.SmoothReflection

/-!
# Matching the boundary point data of two preparations
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint PinPair PinPair.Stable IntervalDiagram
universe u v w
namespace Preparation
variable {α : Type w} (P R : Preparation.{u,v,w} α)

def atName (x : α) := (P.allNames (.inr x)).choose

@[simp] theorem names_atName (x : α) : P.space.names (P.atName x) = .inr x :=
  (P.allNames (.inr x)).choose_spec

def boundaryPoint (x : α) : Point := P.space.ends.pointData (P.atName x)

theorem adjoint_name (x : α) : P.adjoint.names (P.atName x) = .inl x := by
  change (Equiv.sumComm Empty α) (P.space.names (P.atName x)) = _
  rw [P.names_atName]
  rfl

theorem fits_middle (x : α) (h : P.boundaryPoint x = R.boundaryPoint x) :
    (R.space.sum P.adjoint).Fits (middle Empty Empty x) := by
  let e := boundarySumEquiv R.space.boundary P.adjoint.boundary
  refine ⟨e (.inl (R.atName x)),e (.inr (P.atName x)),?_,?_,?_,?_,?_⟩
  · rw [Space.sum_names]
    exact congrArg Sum.inl (R.names_atName x)
  · rw [Space.sum_names]
    exact congrArg Sum.inr (P.adjoint_name x)
  · change (sumEnds R.space.ends P.adjoint.ends).pointData _ =
      (sumEnds R.space.ends P.adjoint.ends).pointData _
    rw [sumEnds_pointData,sumEnds_pointData]
    exact h.symm
  · change (sumEnds R.space.ends P.adjoint.ends).input _ = _
    rw [sumEnds_input]
    exact R.out _
  · change (sumEnds R.space.ends P.adjoint.ends).input _ = _
    rw [sumEnds_input]
    exact P.incoming _

end Preparation

end Wormholes.SmoothOne

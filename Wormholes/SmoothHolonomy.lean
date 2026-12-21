module

public import Wormholes.SmoothClosedComponents
public import Wormholes.SmoothLoopTransportBase
public import Wormholes.StabilizedCircles

/-!
# Closed component signs recorded with their multiplicities
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] {B : Set M}

namespace ClosedPart

/-- Test whether the cover over this component admits a continuous section.
For a double cover or a two-axis frame cover we relate this to path lifting. -/
def code (π : E → M) (c : ClosedPart B) : ℤˣ :=
  if HasSection π c.points then 1 else -1

@[simp] theorem code_one_iff (π : E → M) (c : ClosedPart B) :
    code π c = 1 ↔ HasSection π c.points := by
  by_cases h : HasSection π c.points <;> simp [code,h]

theorem code_eq (π : E → M) (c : ClosedPart B) (s : ℤˣ)
    (he : s = 1 ↔ HasSection π c.points) : code π c = s := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · exact (code_one_iff π c).mpr (he.mp rfl)
  · have hn : ¬ HasSection π c.points := fun h => (by decide : (-1 : ℤˣ) ≠ 1) (he.mpr h)
    simp [code,hn]

end ClosedPart

variable (B) [Finite (ClosedPart B)]

def closedCodes (π : E → M) : Circles :=
  Multiplicative.ofAdd (Set.finite_univ.toFinset.val.map (ClosedPart.code (B := B) π))

def frameCircles (π : E → M) := circleEquiv (closedCodes B π)

theorem frameCircles_eq (π : E → M) :
    frameCircles B π = Set.finite_univ.toFinset.val.map
      (fun c : ClosedPart B => holonomy (ClosedPart.code π c)) := by
  change (Set.finite_univ.toFinset.val.map (ClosedPart.code (B := B) π)).map holonomy = _
  rw [Multiset.map_map]
  rfl

theorem frameCircles_card (π : E → M) :
    (frameCircles B π).card = Nat.card (ClosedPart B) := by
  rw [frameCircles_eq,Multiset.card_map]
  let := Fintype.ofFinite (ClosedPart B)
  simp [Nat.card_eq_fintype_card]

theorem frameCircles_mem (π : E → M) (q : Holonomy) :
    q ∈ frameCircles B π ↔ ∃ c : ClosedPart B, holonomy (ClosedPart.code π c) = q := by
  rw [frameCircles_eq]
  simp

end Wormholes.SmoothOne

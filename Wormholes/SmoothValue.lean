module

public import Wormholes.SmoothSumDiagram
public import Wormholes.SmoothDiagramMap
public import Wormholes.IntervalPartitionSign

/-!
# The product of circle signs on closed components of an actual covering
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPair
variable {N E H : Type*} [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace H]
    {B : Set M} {C : Set N} {π : E → M} {ρ : H → N}

/-- Only closed components contribute. Applied with empty boundary,
this assigns the value to a closed manifold equipped with a covering. -/
def value (B : Set M) [Finite (ClosedPart B)] (π : E → M) : ℂ :=
  Circles.ζ (closedCodes B π)

theorem value_map [Finite (ClosedPart B)] [Finite (ClosedPart C)]
    (f : M ≃ₜ N) (g : E ≃ₜ H) (hb : f '' B = C) (hπ : ∀ z, ρ (g z) = f (π z)) :
    value C ρ = value B π := by
  rw [value,value,closedCodes_map f g hb hπ]

theorem value_sum [Finite (ClosedPart B)] [Finite (ClosedPart C)]
    [Finite (ClosedPart (B.disjSum C))] :
    value (B.disjSum C) (Sum.map π ρ) = value B π * value C ρ := by
  rw [value,value,value,closedCodes_sum,map_mul]

variable (B) [Finite (ClosedPart B)] (π)

theorem value_sq : value B π ^ 2 = 1 := by
  rw [value,Circles.ζ_apply,← Int.cast_pow,Circles.partitionSign_sq,Int.cast_one]

theorem value_cases : value B π = 1 ∨ value B π = -1 :=
  sq_eq_one_iff.mp (value_sq B π)

theorem value_real : star (value B π) = value B π := by
  rcases value_cases B π with h|h <;> rw [h] <;> simp

theorem closedCodes_empty [IsEmpty (ClosedPart B)] : closedCodes B π = 1 := by
  have he : (Set.finite_univ.toFinset : Finset (ClosedPart B)) = ∅ := by
    ext x
    exact isEmptyElim x
  rw [closedCodes,he]
  rfl

theorem value_empty [IsEmpty (ClosedPart B)] : value B π = 1 := by
  rw [value,closedCodes_empty,map_one]

theorem value_of_unique [Unique (ClosedPart B)] (c : ClosedPart B) :
    value B π = if HasSection π c.points then -1 else 1 := by
  have he : (Set.finite_univ.toFinset : Finset (ClosedPart B)) = {c} := by
    ext d
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim d c),
      fun _ => Set.finite_univ.mem_toFinset.mpr (Set.mem_univ _)⟩
  have ht : closedCodes B π = Circles.single (ClosedPart.code π c) := by
    rw [closedCodes,he]
    rfl
  rw [value,ht,ClosedPart.code]
  split
  · exact Circles.periodic
  · exact Circles.antiperiodic

end Wormholes.SmoothOne

module

public import Mathlib

/-!
# Finite open covers of compact spaces

This helper requires neither separation assumptions nor nonempty index or
underlying types.
-/

public section

namespace Wormholes.SmoothOne

/-- Every indexed open cover of a compact space has a finite subcover. -/
theorem finite_open_cover {M A : Type*} [TopologicalSpace M] [CompactSpace M]
    (U : A → Set M) (ho : ∀ a, IsOpen (U a)) (hcover : ∀ x, ∃ a, x ∈ U a) :
    ∃ S : Finset A, ∀ x, ∃ a ∈ S, x ∈ U a := by
  classical
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_finite_subcover
    U ho (by
      intro x _
      exact Set.mem_iUnion.mpr (hcover x))
  refine ⟨S, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
  obtain ⟨haS, hax⟩ := Set.mem_iUnion.mp ha
  exact ⟨a, haS, hax⟩

end Wormholes.SmoothOne

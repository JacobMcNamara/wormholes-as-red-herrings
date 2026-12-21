module

public import Wormholes.SmoothClassifiedSumComponents

/-! # Finitely many connected components of a disjoint sum -/

public section

namespace Wormholes.SmoothOne

open Set Topology

/-- A disjoint sum of spaces with finitely many components has finitely many components. -/
theorem finite_components_sum {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)] :
    Finite (ConnectedComponents (M ⊕ N)) := by
  apply Finite.of_surjective
    (Sum.elim (componentInl (N := N)) (componentInr (M := M)))
  intro c
  obtain ⟨z, hz⟩ := part_nonempty c
  have hc : part c = connectedComponent z := by
    rw [← (show ConnectedComponents.mk z = c from hz), part_mk]
  cases z with
  | inl x =>
    refine ⟨Sum.inl (ConnectedComponents.mk x), ?_⟩
    apply part_injective
    change part (componentInl (ConnectedComponents.mk x)) = part c
    rw [componentInl_part, hc, connectedComponent_inl, part_mk]
  | inr x =>
    refine ⟨Sum.inr (ConnectedComponents.mk x), ?_⟩
    apply part_injective
    change part (componentInr (ConnectedComponents.mk x)) = part c
    rw [componentInr_part, hc, connectedComponent_inr, part_mk]

end Wormholes.SmoothOne

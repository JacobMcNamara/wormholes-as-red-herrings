module
public import Mathlib.Topology.Compactness.Compact

/-!
# Satisfying infinitely many closed constraints on a compact family
-/
public section
namespace Wormholes

theorem compact_constraints {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : X → Prop) (hs : IsClosed {x | S x})
    (C : I → X → Prop) (hc : ∀ i, IsClosed {x | C i x}) :
    (∃ x, S x ∧ ∀ i, C i x) ↔ ∀ t : Finset I, ∃ x, S x ∧ ∀ i ∈ t, C i x := by
  constructor
  · rintro ⟨x, hx, ha⟩ t
    exact ⟨x, hx, fun i _ => ha i⟩
  · intro h
    have hn : ∀ t : Finset I, ({x | S x} ∩ ⋂ i ∈ t, {x | C i x}).Nonempty := by
      intro t
      obtain ⟨x, hx, ht⟩ := h t
      exact ⟨x, hx, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ht i hi⟩
    obtain ⟨x, hx, ha⟩ := hs.isCompact.inter_iInter_nonempty (fun i => {x | C i x}) hc hn
    exact ⟨x, hx, fun i => Set.mem_iInter.mp ha i⟩

end Wormholes

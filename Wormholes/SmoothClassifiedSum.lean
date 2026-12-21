module

public import Wormholes.SmoothClassifiedSumBase

/-! # Disjoint unions preserve the interval-circle classification and endpoint pairing -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Classified

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} (h : Classified B) (k : Classified C)

include h k

/-- Disjoint union of two classified spaces. -/
theorem sum : Classified (B.disjSum C) where
  shape z := by
    cases z with
    | inl x =>
      rw [connectedComponent_inl]
      rcases h.shape x with hs | hl
      · exact Or.inl (hs.mapOpen Sum.inl IsOpenEmbedding.inl (by simp))
      · exact Or.inr (hl.mapOpen Sum.inl IsOpenEmbedding.inl (by simp))
    | inr x =>
      rw [connectedComponent_inr]
      rcases k.shape x with hs | hl
      · exact Or.inl (hs.mapOpen Sum.inr IsOpenEmbedding.inr (by simp))
      · exact Or.inr (hl.mapOpen Sum.inr IsOpenEmbedding.inr (by simp))

/-- The canonical boundary equivalence intertwines the endpoint pairings. -/
theorem sum_mate (x : B ⊕ C) :
    (h.sum k).mate (boundarySumEquiv B C x) =
      boundarySumEquiv B C (Sum.map h.mate k.mate x) := by
  apply ((h.sum k).mate_iff _ _).mpr
  cases x with
  | inl x =>
    constructor
    · intro he
      exact h.mate_ne x (Sum.inl.inj ((boundarySumEquiv B C).injective he))
    · change Sum.inl (h.mate x).val ∈ connectedComponent (Sum.inl x.val : M ⊕ N)
      rw [connectedComponent_inl]
      exact ⟨_, h.mate_mem x, rfl⟩
  | inr x =>
    constructor
    · intro he
      exact k.mate_ne x (Sum.inr.inj ((boundarySumEquiv B C).injective he))
    · change Sum.inr (k.mate x).val ∈ connectedComponent (Sum.inr x.val : M ⊕ N)
      rw [connectedComponent_inr]
      exact ⟨_, k.mate_mem x, rfl⟩

end Wormholes.SmoothOne.Classified

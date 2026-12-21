module

public import Wormholes.GermCollarCut

/-!
# The boundary after removing an open collar
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Filter Set
open scoped Topology

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {K S : Set X} {e : OpenPartialHomeomorph (ℝ × B) X} {a r : ℝ}

theorem collarCutSlice_subset_frontier_collarCut (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hk : ∀ s ∈ Ioo (-a) a, ∀ b : B, e (s,b) ∈ K ↔ s ≤ 0) (hr : 0 < r) (hra : r < a) :
    collarCutSlice e r ⊆ frontier (collarCut K e a r) := by
  rintro _ ⟨⟨s,b⟩,hz,rfl⟩
  have he : s = -r := hz.1
  subst s
  have ht : -r ∈ Ioo (-a) a := ⟨neg_lt_neg hra, (neg_neg_of_pos hr).trans (hr.trans hra)⟩
  have hm := (mem_collarCut_iff hk hs hr hra ht b).mpr le_rfl
  apply (mem_frontier_iff_notMem_interior hm).mpr
  intro h
  have hc : ContinuousAt (fun t => e (t,b)) (-r) :=
    (e.continuousAt (hs ⟨ht,mem_univ b⟩)).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hi : -r ∈ interior (Iic (-r)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      hc.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)] with t h₁ h₂
    exact (mem_collarCut_iff hk hs hr hra h₁ b).mp h₂
  rw [interior_Iic] at hi
  exact (lt_irrefl _) hi

theorem frontier_collarCut [T2Space X] [CompactSpace B] (hK : IsCompact K)
    (hf : frontier K = S ∪ e '' ({0} ×ˢ univ))
    (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hk : ∀ s ∈ Ioo (-a) a, ∀ b : B, e (s,b) ∈ K ↔ s ≤ 0)
    (hd : Disjoint S (collarBand e r)) (hr : 0 < r) (hra : r < a) :
    frontier (collarCut K e a r) = S ∪ collarCutSlice e r := by
  have hb := (isCompact_collarBand hs hr hra).isClosed
  have hw : e '' ({0} ×ˢ univ) ⊆ collarBand e r :=
    image_mono (prod_mono_left (singleton_subset_iff.mpr ⟨(neg_neg_of_pos hr).le,le_rfl⟩))
  apply Subset.antisymm
  · intro x hx
    have hc := (isCompact_collarCut hK hs hra).isClosed.frontier_subset hx
    by_cases h : x ∈ collarBand e r
    · rw [← collarCut_inter_band hk hs hr hra]
      exact Or.inr ⟨hc,h⟩
    have hfk : x ∈ frontier K := by
      apply (mem_frontier_iff_notMem_interior (show x ∈ K from hc.1)).mpr
      intro hi
      apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp hi,hb.isOpen_compl.mem_nhds h] with y hy hn
      rw [← collarCut_union_band hk hr hra] at hy
      exact hy.resolve_right hn
    rw [hf] at hfk
    exact Or.inl (hfk.resolve_right (fun hy => h (hw hy)))
  · refine union_subset ?_ (collarCutSlice_subset_frontier_collarCut hs hk hr hra)
    have hS : S ⊆ frontier K := hf.symm ▸ subset_union_left
    intro x hx
    have hc := subset_collarCut_of_disjoint hk hr hra (hS.trans hK.isClosed.frontier_subset) hd hx
    exact (mem_frontier_iff_notMem_interior hc).mpr
      (fun hi => (hS hx).2 (interior_mono sdiff_subset hi))

end Wormholes.Spatial.Germ

module

public import Mathlib.Topology.Separation.Regular

/-!
# Local constructions on compact supports

Local witnesses live on compact pieces. Keeping a larger compact witness
at each induction step avoids requiring restriction to arbitrary subsets.
When restriction is available, regularity supplies the compact witnesses
by shrinking the given neighborhoods.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Set Filter
open scoped Topology

theorem compact_local {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {K : Set X} (hk : IsCompact K) (p : Set X → Prop) (he : p ∅)
    (hu : ∀ A B : Set X, A ⊆ K → B ⊆ K → IsCompact A → IsCompact B → p A → p B → p (A ∪ B))
    (hl : ∀ x ∈ K, ∃ V ∈ 𝓝 x, p (K ∩ V) ∧ IsCompact (K ∩ V)) : p K := by
  have h : ∃ C ⊆ K, IsCompact C ∧ p C ∧ K ⊆ C := by
    refine hk.induction_on (p := fun s => ∃ C ⊆ K, IsCompact C ∧ p C ∧ s ⊆ C)
      ⟨∅,empty_subset _,isCompact_empty,he,Subset.rfl⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C,hC,hc,hp,ht⟩
      exact ⟨C,hC,hc,hp,hst.trans ht⟩
    · rintro s t ⟨A,hA,ha,pa,hs⟩ ⟨B,hB,hb,pb,ht⟩
      exact ⟨A ∪ B,union_subset hA hB,ha.union hb,hu A B hA hB ha hb pa pb,
        union_subset_union hs ht⟩
    · intro x hx
      obtain ⟨V,hV,hp,hc⟩ := hl x hx
      exact ⟨K ∩ V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV),
        K ∩ V,inter_subset_left,hc,hp,Subset.rfl⟩
  obtain ⟨C,hC,_,hp,hs⟩ := h
  exact Subset.antisymm hC hs ▸ hp

theorem compact_local_of_eventually {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {K : Set X} (hk : IsCompact K) (p : Set X → Prop) (he : p ∅)
    (hu : ∀ A B : Set X, A ⊆ K → B ⊆ K → IsCompact A → IsCompact B → p A → p B → p (A ∪ B))
    (hm : ∀ A B : Set X, A ⊆ B → p B → p A)
    (hl : ∀ x ∈ K, ∃ V ∈ 𝓝 x, p (K ∩ V)) : p K := by
  apply compact_local hk p he hu
  intro x hx
  obtain ⟨V,hV,hp⟩ := hl x hx
  obtain ⟨W,hW,hc,hs⟩ := exists_mem_nhds_isClosed_subset hV
  exact ⟨W,hW,hm _ _ (inter_subset_inter_right K hs) hp,hk.inter_right hc⟩

end Wormholes.Spatial.Germ

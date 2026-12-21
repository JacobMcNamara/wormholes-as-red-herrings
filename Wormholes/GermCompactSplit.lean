module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Splitting a compact region between two boundary sets

The complements of the two boundary sets form an open cover. A compact
refinement gives two closed pieces. Away from their overlap each piece
has the same frontier as the original region.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Set

private theorem split_frontier {X : Type*} [TopologicalSpace X] {K S T U V : Set X}
    (hu : IsClosed U) (hv : IsClosed V) (he : U ∪ V = K)
    (hd : Disjoint T U) (hf : frontier K = S ∪ T) :
    frontier U ⊆ (U ∩ V) ∪ S := by
  intro x hx
  have xu := hu.frontier_subset hx
  by_cases xv : x ∈ V
  · exact Or.inl ⟨xu,xv⟩
  have xk : x ∈ K := he ▸ (show x ∈ U ∪ V from Or.inl xu)
  have xf : x ∈ frontier K := by
    apply (mem_frontier_iff_notMem_interior xk).mpr
    intro h
    have hsub : interior K ∩ Vᶜ ⊆ U := by
      intro z hz
      have hz' : z ∈ U ∪ V := he.symm ▸ interior_subset hz.1
      exact hz'.resolve_right hz.2
    exact hx.2 (interior_maximal hsub (isOpen_interior.inter hv.isOpen_compl) ⟨h,xv⟩)
  rw [hf] at xf
  exact Or.inr (xf.resolve_right (fun xt => disjoint_left.mp hd xt xu))

theorem compact_split {X : Type*} [TopologicalSpace X] [T2Space X] {K S T : Set X}
    (hk : IsCompact K) (hs : IsCompact S) (ht : IsCompact T)
    (hd : Disjoint S T) (hf : frontier K = S ∪ T) :
    ∃ U V : Set X, IsCompact U ∧ IsCompact V ∧ U ∪ V = K ∧ Disjoint S V ∧
      Disjoint T U ∧ frontier U ⊆ (U ∩ V) ∪ S ∧ frontier V ⊆ (U ∩ V) ∪ T := by
  have hc : K ⊆ Tᶜ ∪ Sᶜ := by
    intro x _
    by_cases hx : x ∈ T
    · exact Or.inr (fun h => disjoint_left.mp hd h hx)
    · exact Or.inl hx
  obtain ⟨U,V,hu,hv,lt,ls,he⟩ :=
    hk.binary_compact_cover ht.isClosed.isOpen_compl hs.isClosed.isOpen_compl hc
  have ds : Disjoint S V := disjoint_left.mpr fun _ h k => ls k h
  have dt : Disjoint T U := disjoint_left.mpr fun _ h k => lt k h
  refine ⟨U,V,hu,hv,he.symm,ds,dt,split_frontier hu.isClosed hv.isClosed he.symm dt hf,?_⟩
  rw [inter_comm]
  exact split_frontier hv.isClosed hu.isClosed ((union_comm V U).trans he.symm) ds
    (hf.trans (union_comm S T))

end Wormholes.Spatial.Germ

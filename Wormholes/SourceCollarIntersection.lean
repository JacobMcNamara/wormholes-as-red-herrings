module

public import Wormholes.SourceCollarRegions

/-!
# Frontier of a simultaneous collar cut

Retain the intersection with the original region, also when there are no
outgoing components. Off the removed strips the original region is locally
unchanged. Within each short cylinder the new frontier is the slice at the cut.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.CollarRegions

open Set
variable {Y ι : Type*} [TopologicalSpace Y]
  {X U : Set Y} {D B C S : ι → Set Y}


structure Cuts (X U : Set Y) (C B S : ι → Set Y) : Prop where
  compact : IsCompact X
  cores : ∀ i, IsCompact (C i)
  bands : ∀ i, IsCompact (B i)
  cover : ∀ i, X = C i ∪ B i
  meet : ∀ i, C i ∩ B i = S i
  outgoing : ∀ i, S i ⊆ frontier (C i)
  incoming : U ⊆ frontier X
  old : frontier X ⊆ U ∪ ⋃ i, B i
  away : ∀ i, Disjoint U (B i)
  separate : Pairwise fun i j => Disjoint (B i) (B j)

def core (X : Set Y) (C : ι → Set Y) := X ∩ ⋂ i, C i

namespace Cuts
variable (m : Cuts X U C B S)
include m

theorem subset (i : ι) : C i ⊆ X := subset_union_left.trans (m.cover i).ge

theorem cover_core : X ⊆ core X C ∪ ⋃ i, B i := by
  intro x hx
  by_cases h : x ∈ ⋃ i, B i
  · exact Or.inr h
  exact Or.inl ⟨hx,mem_iInter.mpr fun i => ((m.cover i).le hx).resolve_right
    (fun e => h (mem_iUnion.mpr ⟨i,e⟩))⟩

theorem cover_rest (i : ι) : C i ⊆ core X C ∪ rest B i := by
  intro x hx
  by_cases h : x ∈ rest B i
  · exact Or.inr h
  have hX := m.subset i hx
  refine Or.inl ⟨hX,mem_iInter.mpr fun j => ?_⟩
  by_cases e : j = i
  · subst j
    exact hx
  exact ((m.cover j).le hX).resolve_right (fun h' => h (mem_iUnion.mpr ⟨⟨j,e⟩,h'⟩))

theorem cutSlice_in_collar (i : ι) : S i ⊆ B i := (m.meet i).ge.trans inter_subset_right

theorem meet_core (i : ι) : core X C ∩ B i = S i := by
  rw [← m.meet i]
  exact Subset.antisymm (fun _ h => ⟨mem_iInter.mp h.1.2 i,h.2⟩) (fun _ h =>
    ⟨(m.cover_rest i h.1).resolve_right (disjoint_left.mp (rest_disjoint m.separate i) h.2),h.2⟩)

theorem avoids : Disjoint U (⋃ i, B i) := disjoint_iUnion_right.mpr m.away

variable [T2Space Y]

theorem compact_core : IsCompact (core X C) :=
  m.compact.inter_right (isClosed_iInter fun i => (m.cores i).isClosed)

theorem frontier_core [Finite ι] : frontier (core X C) = U ∪ ⋃ i, S i := by
  apply Subset.antisymm
  · intro x hx
    have hc := m.compact_core.isClosed.frontier_subset hx
    by_cases hb : x ∈ ⋃ i, B i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      exact Or.inr (mem_iUnion.mpr ⟨i,(m.meet_core i).le ⟨hc,hi⟩⟩)
    have hf : x ∈ frontier X := by
      apply (mem_frontier_iff_notMem_interior hc.1).mpr
      intro h
      apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp h,
        (isCompact_iUnion m.bands).isClosed.isOpen_compl.mem_nhds hb] with y hy he
      exact (m.cover_core hy).resolve_right he
    exact Or.inl ((m.old hf).resolve_right hb)
  · rintro x (h|h)
    · have hx := m.incoming h
      have hc := (m.cover_core (m.compact.isClosed.frontier_subset hx)).resolve_right
        (disjoint_left.mp m.avoids h)
      exact (mem_frontier_iff_notMem_interior hc).mpr
        (fun hu => hx.2 (interior_mono inter_subset_left hu))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hc := ((m.meet_core i).ge hi).1
      have hk : core X C ⊆ C i := fun _ h => mem_iInter.mp h.2 i
      exact (mem_frontier_iff_notMem_interior hc).mpr
        (fun hu => (m.outgoing i hi).2 (interior_mono hk hu))

end Cuts
end Wormholes.Source.SmoothStack.GermRep.CollarRegions

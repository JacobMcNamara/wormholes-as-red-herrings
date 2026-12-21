module

public import Wormholes.SmoothArcEnds

/-!
# Embedded open intervals are connected components after cutting at their ends
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace ChartArc
variable (a : ChartArc M)

theorem middle_subset_range : a.middle ⊆ Set.range a.path :=
  Set.image_subset_range _ _

theorem middle_nonempty : a.middle.Nonempty := by
  obtain ⟨t,ht,th⟩ := exists_between a.lt
  exact ⟨_,(a.path_mem_middle ⟨t,ht.le,th.le⟩).mpr ⟨ht,th⟩⟩

theorem coord_open :
    Subtype.val '' {z : Set.Icc a.lo a.hi | a.lo < z.val ∧ z.val < a.hi} = Ioo a.lo a.hi := by
  ext t
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro ht
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,ht,rfl⟩

theorem connected_middle : IsConnected a.middle := by
  refine ⟨a.middle_nonempty,IsPreconnected.image ?_ a.path a.path.continuous.continuousOn⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [a.coord_open]
  exact isPreconnected_Ioo

theorem range_closed [T2Space M] : IsClosed (Set.range a.path) :=
  (isCompact_range a.path.continuous).isClosed

theorem closure_middle [T2Space M] : closure a.middle = Set.range a.path := by
  refine (closure_minimal a.middle_subset_range a.range_closed).antisymm ?_
  rintro _ ⟨z,rfl⟩
  apply mem_closure_image a.path.continuous.continuousAt
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,coord_open,closure_Ioo a.lt.ne]
  exact z.property

/-- Both endpoints have been cut and there are no cuts inside the arc. -/
structure Piece (F : Set M) : Prop where
  left : a.left ∈ F
  right : a.right ∈ F
  clear : a.middle ⊆ Fᶜ

variable {a} {F : Set M}

theorem Piece.component [T2Space M] (h : a.Piece F) {x : M} (hx : x ∈ a.middle) :
    connectedComponentIn Fᶜ x = a.middle := by
  refine Set.Subset.antisymm ?_
    (a.connected_middle.isPreconnected.subset_connectedComponentIn hx h.clear)
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
    a.open_middle a.range_closed.isOpen_compl
  · exact disjoint_compl_right.mono_left a.middle_subset_range
  · intro z hz
    by_cases hm : z ∈ Set.range a.path
    · rw [range_eq] at hm
      have hn := connectedComponentIn_subset _ _ hz
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with hm|rfl|rfl
      · exact Or.inl hm
      · exact (hn h.left).elim
      · exact (hn h.right).elim
    · exact Or.inr hm
  · exact ⟨x,mem_connectedComponentIn (h.clear hx),hx⟩

theorem Piece.same_or_disjoint [T2Space M] {b : ChartArc M} (ha : a.Piece F) (hb : b.Piece F) :
    a.middle = b.middle ∨ Disjoint a.middle b.middle := by
  by_cases hd : Disjoint a.middle b.middle
  · exact Or.inr hd
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hd
  exact Or.inl ((ha.component hx).symm.trans (hb.component hy))

end ChartArc

end Wormholes.SmoothOne

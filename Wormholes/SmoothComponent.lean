module

public import Wormholes.SmoothRegular

/-! # Components determined by one or two adjacent regions -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Decomposition

open Set Topology
open scoped Classical

variable {M : Type*} [TopologicalSpace M] {P : Decomposition M}

theorem region_open {r : Set M} (hr : r ∈ P.regions) : IsOpen r := by
  obtain ⟨a,_,rfl⟩ := P.valid r hr
  exact a.open_middle

theorem region_connected {r : Set M} (hr : r ∈ P.regions) : IsConnected r := by
  obtain ⟨a,_,rfl⟩ := P.valid r hr
  exact a.connected_middle

variable [T2Space M]

theorem mem_region_of_closure_not_cut {r : Set M} (hr : r ∈ P.regions)
    {x : M} (hx : x ∈ closure r) (hn : x ∉ P.cuts) : x ∈ r := by
  obtain ⟨a,ha,rfl⟩ := P.valid r hr
  rw [a.closure_middle,a.range_eq] at hx
  simp only [mem_union,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with hx | rfl | rfl
  · exact hx
  · exact (hn ha.left).elim
  · exact (hn ha.right).elim

namespace Regular

variable {B : Set M} (h : P.Regular B) {r s : Set M} {x : M}

include h

theorem closure_isClopen (hr : r ∈ P.regions)
    (ha : ∀ v ∈ P.cuts, v ∈ closure r → P.adjacent v = {r}) :
    IsClopen (closure r) := by
  refine ⟨isClosed_closure,?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  by_cases hc : v ∈ P.cuts
  · apply mem_interior_iff_mem_nhds.mp
    apply h.near
    intro t ht
    rw [ha v hc hv,Finset.mem_singleton] at ht
    subst t
    exact subset_rfl
  · exact Filter.mem_of_superset
      ((region_open hr).mem_nhds (mem_region_of_closure_not_cut hr hv hc)) subset_closure

/-- A region with no other region at either endpoint is an entire component. -/
theorem connectedComponent_single (hr : r ∈ P.regions)
    (ha : ∀ v ∈ P.cuts, v ∈ closure r → P.adjacent v = {r})
    (hx : x ∈ closure r) : connectedComponent x = closure r :=
  subset_antisymm ((h.closure_isClopen hr ha).connectedComponent_subset hx)
    ((region_connected hr).closure.subset_connectedComponent hx)

theorem pair_isClopen (hr : r ∈ P.regions) (hs : s ∈ P.regions)
    (ha : ∀ v ∈ P.cuts, v ∈ closure r ∪ closure s → P.adjacent v = {r,s}) :
    IsClopen (closure r ∪ closure s) := by
  refine ⟨isClosed_closure.union isClosed_closure,?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  by_cases hc : v ∈ P.cuts
  · exact mem_interior_iff_mem_nhds.mp (h.pair_interior (ha v hc hv))
  · rcases hv with hv | hv
    · exact Filter.mem_of_superset
        ((region_open hr).mem_nhds (mem_region_of_closure_not_cut hr hv hc))
        (subset_closure.trans subset_union_left)
    · exact Filter.mem_of_superset
        ((region_open hs).mem_nhds (mem_region_of_closure_not_cut hs hv hc))
        (subset_closure.trans subset_union_right)

/-- Two touching region closures with no further incident region form a component. -/
theorem connectedComponent_pair (hr : r ∈ P.regions) (hs : s ∈ P.regions)
    (hinter : (closure r ∩ closure s).Nonempty)
    (ha : ∀ v ∈ P.cuts, v ∈ closure r ∪ closure s → P.adjacent v = {r,s})
    (hx : x ∈ closure r ∪ closure s) :
    connectedComponent x = closure r ∪ closure s :=
  subset_antisymm ((h.pair_isClopen hr hs ha).connectedComponent_subset hx)
    ((region_connected hr).closure.union hinter (region_connected hs).closure
      |>.subset_connectedComponent hx)

end Regular
end Wormholes.SmoothOne.Decomposition

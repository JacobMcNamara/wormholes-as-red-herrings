module

public import Wormholes.SmoothIncidence

/-!
# The local structure of the decomposition near a cut
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace Decomposition

variable (P : Decomposition M) (B : Set M)

/-- Boundary cuts have one side, all other cuts have two. -/
structure Regular : Prop where
  boundary : B ⊆ ↑P.cuts
  degree : ∀ v ∈ P.cuts, (P.adjacent v).card = if v ∈ B then 1 else 2

variable {P B} {v : M}

theorem Regular.one (h : P.Regular B) (hv : v ∈ B) :
    (P.adjacent v).card = 1 := by
  rw [h.degree v (h.boundary hv)]
  simp [hv]

theorem Regular.two (h : P.Regular B) (hv : v ∈ P.cuts) (hn : v ∉ B) :
    (P.adjacent v).card = 2 := by
  rw [h.degree v hv]
  simp [hn]

theorem Regular.pos (h : P.Regular B) (hv : v ∈ P.cuts) :
    (P.adjacent v).Nonempty := by
  rw [← Finset.card_pos,h.degree v hv]
  split <;> decide

theorem Regular.covers (h : P.Regular B) (x : M) :
    ∃ r ∈ P.regions, x ∈ closure r := by
  by_cases hx : x ∈ P.cuts
  · obtain ⟨r,hr⟩ := h.pos hx
    exact ⟨r,P.mem_adjacent.mp hr⟩
  · obtain ⟨r,hr,hxr⟩ := P.covers x hx
    exact ⟨r,hr,subset_closure hxr⟩

theorem Regular.near (h : P.Regular B) (S : Set M)
    (hs : ∀ r ∈ P.adjacent v, closure r ⊆ S) : v ∈ interior S := by
  let T := ⋃ r ∈ P.regions \ P.adjacent v, closure r
  have ht : IsClosed T :=
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  have hv : v ∉ T := by
    intro hv'
    obtain ⟨r,hr,hvr⟩ := mem_iUnion₂.mp hv'
    exact (Finset.mem_sdiff.mp hr).2 (P.mem_adjacent.mpr ⟨(Finset.mem_sdiff.mp hr).1,hvr⟩)
  have hc : Tᶜ ⊆ S := by
    intro x hx
    obtain ⟨r,hr,hxr⟩ := h.covers x
    by_cases ha : r ∈ P.adjacent v
    · exact hs r ha hxr
    exact (hx (mem_iUnion₂.mpr ⟨r,Finset.mem_sdiff.mpr ⟨hr,ha⟩,hxr⟩)).elim
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ht.isOpen_compl.mem_nhds hv) hc)

theorem Regular.pair_interior (h : P.Regular B) {r s : Set M} (he : P.adjacent v = {r,s}) :
    v ∈ interior (closure r ∪ closure s) := by
  apply h.near
  intro t ht
  rw [he,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

variable [T2Space M]

theorem intersection_cuts (P : Decomposition M) {r s : Set M} (hr : r ∈ P.regions)
    (hs : s ∈ P.regions) (hn : r ≠ s) :
    closure r ∩ closure s ⊆ (↑P.cuts : Set M) := by
  obtain ⟨a,ha,rfl⟩ := P.valid _ hr
  obtain ⟨b,hb,rfl⟩ := P.valid _ hs
  rw [a.closure_middle,b.closure_middle,a.range_eq,b.range_eq]
  have hd := (ha.same_or_disjoint hb).resolve_left hn
  rintro x ⟨hx,hy⟩
  simp only [mem_union,mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with hx|rfl|rfl
  · rcases hy with hy|rfl|rfl
    · exact (disjoint_left.mp hd hx hy).elim
    · exact hb.left
    · exact hb.right
  · exact ha.left
  · exact ha.right

end Decomposition

end Wormholes.SmoothOne

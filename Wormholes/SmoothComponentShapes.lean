module

public import Wormholes.SmoothReduced
public import Wormholes.SmoothComponent

/-!
# Interval and two-arc circle components, with their precise boundary intersections
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

/-- An interval component with exactly its two endpoints on the boundary. -/
def Segment (B C : Set M) : Prop :=
  ∃ a : ChartArc M, C = Set.range a.path ∧ C ∩ B = {a.left,a.right}

/-- A circle presented by two embedded arcs, with no boundary. -/
def Loop (B C : Set M) : Prop :=
  ∃ a b : ChartArc M, a.right = b.left ∧ b.right = a.left ∧
    Set.range a.path ∩ Set.range b.path = {a.left,a.right} ∧
    C = Set.range a.path ∪ Set.range b.path ∧ Disjoint C B

namespace Decomposition
variable {P : Decomposition M} {B : Set M} {r s : Set M} {v x : M}

theorem Regular.only (h : P.Regular B) (hv : v ∈ B) (hr : r ∈ P.adjacent v) :
    P.adjacent v = {r} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr)
    (by rw [Finset.card_singleton,h.one hv])).symm

theorem Regular.both (h : P.Regular B) (hv : v ∈ P.cuts) (hn : r ≠ s)
    (hr : r ∈ P.adjacent v) (hs : s ∈ P.adjacent v) :
    P.adjacent v = {r,s} ∧ v ∉ B := by
  have hb : v ∉ B := by
    intro hb
    rw [h.only hb hs,Finset.mem_singleton] at hr
    exact hn hr
  have hsub : ({r,s} : Finset _) ⊆ P.adjacent v := by
    intro t ht
    rw [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hr
    · exact hs
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hn,h.two hv hb])).symm,hb⟩

variable [T2Space M] {a b : ChartArc M}

theorem Regular.segment (h : P.Regular B) (ha : a.Piece (↑P.cuts))
    (hl : a.left ∈ B) (hr : a.right ∈ B) (hx : x ∈ closure a.middle) :
    Segment B (connectedComponent x) := by
  have hm := P.mem_of_piece ha
  have he : connectedComponent x = closure a.middle := by
    refine h.connectedComponent_single hm ?_ hx
    intro v hv hd
    refine h.only ?_ (P.mem_adjacent.mpr ⟨hm,hd⟩)
    rcases (ha.cuts_in_closure hv).mp hd with rfl|rfl
    · exact hl
    · exact hr
  refine ⟨a,he.trans a.closure_middle,?_⟩
  rw [he]
  ext v
  constructor
  · rintro ⟨hv,hb⟩
    exact (ha.cuts_in_closure (h.boundary hb)).mp hv
  · intro hv
    have hb : v ∈ B := by
      simp only [mem_insert_iff,mem_singleton_iff] at hv
      rcases hv with rfl|rfl
      · exact hl
      · exact hr
    exact ⟨(ha.cuts_in_closure (h.boundary hb)).mpr hv,hb⟩

theorem Regular.loop (h : P.Regular B) (ha : a.Piece (↑P.cuts)) (hb : b.Piece (↑P.cuts))
    (hn : a.middle ≠ b.middle) (hj : a.right = b.left) (he : b.right = a.left)
    (hx : x ∈ closure a.middle) : Loop B (connectedComponent x) := by
  have hr := P.mem_of_piece ha
  have hs := P.mem_of_piece hb
  have hi := circle_intersection (P := P) ha hb hn hj he
  have hpair (v : M) (hv : v ∈ P.cuts) (hd : v ∈ closure a.middle ∪ closure b.middle) :
      P.adjacent v = {a.middle,b.middle} ∧ v ∉ B := by
    have ha' := ha.cuts_in_closure hv
    have hb' := hb.cuts_in_closure hv
    rw [mem_union,ha',hb'] at hd
    apply h.both hv hn
    · exact P.mem_adjacent.mpr ⟨hr,ha'.mpr (by grind)⟩
    · exact P.mem_adjacent.mpr ⟨hs,hb'.mpr (by grind)⟩
  have hne : (closure a.middle ∩ closure b.middle).Nonempty := by
    rw [a.closure_middle,b.closure_middle,hi]
    exact ⟨_,Or.inl rfl⟩
  have hc := h.connectedComponent_pair hr hs hne
    (fun v hv hd => (hpair v hv hd).1) (Or.inl hx : x ∈ closure a.middle ∪ closure b.middle)
  refine ⟨a,b,hj,he,hi,?_,?_⟩
  · rwa [← a.closure_middle,← b.closure_middle]
  · rw [hc]
    exact disjoint_left.mpr (fun v hd hv => (hpair v (h.boundary hv) hd).2 hv)

end Decomposition

end Wormholes.SmoothOne

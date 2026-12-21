module

public import Wormholes.SmoothSpliceRegular
public import Wormholes.SmoothJoin

/-!
# In a reduced decomposition the two arcs at an internal cut have a common endpoint
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace ChartArc

theorem Piece.reverse {a : ChartArc M} {F : Set M} (h : a.Piece F) :
    a.reverse.Piece F := by
  constructor
  · rw [a.reverse_left]
    exact h.right
  · rw [a.reverse_right]
    exact h.left
  · rw [a.reverse_middle]
    exact h.clear

end ChartArc

namespace Decomposition
variable [T2Space M] {P : Decomposition M} {B : Set M}
variable {r s : Set M} {v : M} {a b : ChartArc M}

theorem ending_arc (hv : v ∈ P.cuts) (hr : r ∈ P.adjacent v) :
    ∃ a : ChartArc M, a.Piece (↑P.cuts) ∧ a.middle = r ∧ a.right = v := by
  obtain ⟨hm,hd⟩ := P.mem_adjacent.mp hr
  obtain ⟨c,hc,rfl⟩ := P.valid _ hm
  rcases (hc.cuts_in_closure hv).mp hd with he|he
  · exact ⟨c.reverse,hc.reverse,c.reverse_middle,c.reverse_right.trans he.symm⟩
  · exact ⟨c,hc,rfl,he.symm⟩

theorem starting_arc (hv : v ∈ P.cuts) (hr : r ∈ P.adjacent v) :
    ∃ a : ChartArc M, a.Piece (↑P.cuts) ∧ a.middle = r ∧ a.left = v := by
  obtain ⟨c,hc,rfl,hv'⟩ := ending_arc hv hr
  exact ⟨c.reverse,hc.reverse,c.reverse_middle,c.reverse_left.trans hv'⟩

theorem meet_ends (ha : a.Piece (↑P.cuts)) (hb : b.Piece (↑P.cuts))
    (hn : a.middle ≠ b.middle) {x : M} (hx : x ∈ closure a.middle ∩ closure b.middle) :
    (x = a.left ∨ x = a.right) ∧ (x = b.left ∨ x = b.right) := by
  have hv : x ∈ P.cuts := P.intersection_cuts (P.mem_of_piece ha) (P.mem_of_piece hb) hn hx
  exact ⟨(ha.cuts_in_closure hv).mp hx.1,(hb.cuts_in_closure hv).mp hx.2⟩

theorem Reduced.ends_agree (h : P.Reduced B) (ha : a.Piece (↑P.cuts)) (hb : b.Piece (↑P.cuts))
    (hn : a.middle ≠ b.middle) (hj : a.right = b.left) (hi : a.right ∉ B)
    (he : P.adjacent a.right = {a.middle,b.middle}) : b.right = a.left := by
  by_contra hf
  have hm : closure a.middle ∩ closure b.middle = {a.right} := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨h₁,h₂⟩ := meet_ends (P := P) ha hb hn hx
      simp only [mem_singleton_iff]
      grind
    · rw [a.closure_middle,b.closure_middle,a.range_eq,b.range_eq]
      simp [hj]
  have hj' := hm
  have ho := h.toRegular.pair_interior he
  rw [a.closure_middle,b.closure_middle] at hj' ho
  obtain ⟨c,hl,hr,hm'⟩ := a.exists_join b hj hj' ho
  refine h.minimal a.right ha.right hi ⟨a.middle,b.middle,c,he,hm,?_,hm'⟩
  constructor
  · rw [hl]
    exact Finset.mem_erase.mpr ⟨a.left_ne_right,ha.left⟩
  · rw [hr]
    exact Finset.mem_erase.mpr ⟨hj.symm ▸ b.left_ne_right.symm,hb.right⟩
  · rw [hm']
    rintro x ((hx|hx)|hx) hk
    · exact ha.clear hx (Finset.mem_of_mem_erase hk)
    · exact hb.clear hx (Finset.mem_of_mem_erase hk)
    · exact (Finset.mem_erase.mp hk).1 hx

theorem circle_intersection (ha : a.Piece (↑P.cuts)) (hb : b.Piece (↑P.cuts))
    (hn : a.middle ≠ b.middle) (hj : a.right = b.left) (he : b.right = a.left) :
    Set.range a.path ∩ Set.range b.path = {a.left,a.right} := by
  apply Set.Subset.antisymm
  · rw [← a.closure_middle,← b.closure_middle]
    exact fun _ hx => (meet_ends (P := P) ha hb hn hx).1
  · rw [a.range_eq,b.range_eq]
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp [hj,he]

end Decomposition

end Wormholes.SmoothOne

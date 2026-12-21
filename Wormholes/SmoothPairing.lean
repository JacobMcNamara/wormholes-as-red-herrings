module

public import Wormholes.SmoothPairingBase

/-! # Canonical pairing of the boundary points of classified one-manifolds -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Classified

open Set Topology
open scoped Classical

variable {M : Type*} [TopologicalSpace M] {B : Set M} (h : Classified B)

include h

theorem segment_at (x : B) : Segment B (connectedComponent x.val) := by
  rcases h.shape x.val with hs | hl
  · exact hs
  · obtain ⟨_,_,_,_,_,_,hd⟩ := hl
    exact (Set.disjoint_left.mp hd mem_connectedComponent x.property).elim

theorem exists_oriented_arc (x : B) :
    ∃ a : ChartArc M, a.left = x.val ∧ Set.range a.path = connectedComponent x.val ∧
      connectedComponent x.val ∩ B = {x.val,a.right} := by
  obtain ⟨a,hc,hb⟩ := h.segment_at x
  have hx : x.val = a.left ∨ x.val = a.right := by
    have hx : x.val ∈ connectedComponent x.val ∩ B := ⟨mem_connectedComponent,x.property⟩
    rwa [hb,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with hx | hx
  · exact ⟨a,hx.symm,hc.symm,by simpa only [hx] using hb⟩
  · refine ⟨a.reverse,a.reverse_left.trans hx.symm,?_,?_⟩
    · exact a.reverse_range.trans hc.symm
    · rw [a.reverse_right,hx,Set.pair_comm]
      simpa only [hx] using hb

/-- An oriented interval parametrizing the component of a boundary point. -/
def arc (x : B) : ChartArc M := (h.exists_oriented_arc x).choose

@[simp] theorem arc_left (x : B) : (h.arc x).left = x.val :=
  (h.exists_oriented_arc x).choose_spec.1

@[simp] theorem arc_range (x : B) : Set.range (h.arc x).path = connectedComponent x.val :=
  (h.exists_oriented_arc x).choose_spec.2.1

theorem arc_boundary (x : B) :
    connectedComponent x.val ∩ B = {x.val,(h.arc x).right} :=
  (h.exists_oriented_arc x).choose_spec.2.2

theorem arc_right_mem (x : B) : (h.arc x).right ∈ B := by
  have hx : (h.arc x).right ∈ connectedComponent x.val ∩ B := by
    rw [h.arc_boundary x]
    exact Or.inr rfl
  exact hx.2

/-- The unique other boundary point on the same interval component. -/
def mate (x : B) : B := ⟨(h.arc x).right,h.arc_right_mem x⟩

@[simp] theorem arc_right (x : B) : (h.arc x).right = (h.mate x).val := rfl

theorem mate_ne (x : B) : h.mate x ≠ x := by
  intro he
  have he' : (h.arc x).right = x.val := congrArg Subtype.val he
  exact (h.arc x).left_ne_right ((h.arc_left x).trans he'.symm)

theorem mate_mem (x : B) : (h.mate x).val ∈ connectedComponent x.val := by
  rw [← h.arc_range x]
  exact ⟨⟨(h.arc x).hi,(h.arc x).lt.le,le_rfl⟩,rfl⟩

theorem mate_iff (x y : B) :
    h.mate x = y ↔ y ≠ x ∧ y.val ∈ connectedComponent x.val := by
  constructor
  · rintro rfl
    exact ⟨h.mate_ne x,h.mate_mem x⟩
  · rintro ⟨hn,hy⟩
    have he : y.val = x.val ∨ y.val = (h.arc x).right := by
      have hy' : y.val ∈ connectedComponent x.val ∩ B := ⟨hy,y.property⟩
      rwa [h.arc_boundary x,Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
    rcases he with he | he
    · exact (hn (Subtype.ext he)).elim
    · exact Subtype.ext he.symm

@[simp] theorem mate_mate (x : B) : h.mate (h.mate x) = x := by
  apply (h.mate_iff (h.mate x) x).mpr
  refine ⟨(h.mate_ne x).symm,?_⟩
  rw [← connectedComponent_eq (h.mate_mem x)]
  exact mem_connectedComponent

end Wormholes.SmoothOne.Classified

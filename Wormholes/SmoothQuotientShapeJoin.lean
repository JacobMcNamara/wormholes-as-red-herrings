module

public import Wormholes.SmoothQuotientShapeAway

/-! # Joining two different interval components -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)

include gluing in
theorem components_disjoint_of_mate_ne (h : Classified B) (hn : h.mate a ≠ b) :
    Disjoint (connectedComponent a.val) (connectedComponent b.val) := by
  apply connectedComponent_disjoint
  intro he
  apply hn
  exact (h.mate_iff a b).mpr ⟨gluing.ne.symm, he.symm ▸ mem_connectedComponent⟩

variable [CompactSpace M] [T2Space N] [Finite (ConnectedComponents M)]

theorem seam_image_open :
    IsOpen (gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val)) := by
  have hs : gluing.quotientMap ⁻¹' (gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent
    b.val)) =
      connectedComponent a.val ∪ connectedComponent b.val := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (gluing.fiber y x).mp hyx with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h ▸ hy
      · exact h ▸ Or.inr mem_connectedComponent
      · exact h ▸ Or.inl mem_connectedComponent
    · intro hx
      exact ⟨x, hx, rfl⟩
  exact (gluing.saturated_clopen_image
    ((isClopen_component_of_finite a.val).union
      (isClopen_component_of_finite b.val)) hs).2

theorem segment_of_mate_ne (h : Classified B) (hn : h.mate a ≠ b) :
    Segment C (gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val)) := by
  have hd := gluing.components_disjoint_of_mate_ne h hn
  have hab : b.val ∉ connectedComponent a.val :=
    fun hb => Set.disjoint_left.mp hd hb mem_connectedComponent
  have hba : a.val ∉ connectedComponent b.val :=
    fun ha => Set.disjoint_left.mp hd mem_connectedComponent ha
  let c := (h.arc a).reverse
  let d := h.arc b
  have hc : range c.path = connectedComponent a.val := by
    simp only [c, ChartArc.reverse_range, h.arc_range]
  have hd' : range d.path = connectedComponent b.val := h.arc_range b
  have ca : a.val ∉ c.middle := by
    simpa only [c, ChartArc.reverse_middle, ← h.arc_left a] using (h.arc a).left_notMem
  have cb : b.val ∉ c.middle := fun hx => hab (hc ▸ image_subset_range _ _ hx)
  have da : a.val ∉ d.middle := fun hx => hba (hd' ▸ image_subset_range _ _ hx)
  have db : b.val ∉ d.middle := by
    simpa only [d, ← h.arc_left b] using (h.arc b).left_notMem
  let c' := gluing.mapArc c (gluing.injOn_of_away_right (hc.symm ▸ hab)) ca cb
  let d' := gluing.mapArc d (gluing.injOn_of_away_left (hd'.symm ▸ hba)) da db
  have cl : c'.left = gluing.quotientMap (h.mate a).val := by
    simp only [c', mapArc_left, c, ChartArc.reverse_left, h.arc_right]
  have cr : c'.right = gluing.quotientMap a.val := by
    simp only [c', mapArc_right, c, ChartArc.reverse_right, h.arc_left]
  have dl : d'.left = gluing.quotientMap b.val := by simp only [d', mapArc_left, d, h.arc_left]
  have dr : d'.right = gluing.quotientMap (h.mate b).val := by
    simp only [d', mapArc_right, d, h.arc_right]
  have hj : c'.right = d'.left := cr.trans (gluing.seam.trans dl.symm)
  have rc : range c'.path = gluing.quotientMap '' connectedComponent a.val := by
    change range (gluing.mapArc ..).path = _
    rw [mapArc_range, hc]
  have rd : range d'.path = gluing.quotientMap '' connectedComponent b.val := by
    change range (gluing.mapArc ..).path = _
    rw [mapArc_range, hd']
  have hi : range c'.path ∩ range d'.path = {c'.right} := by
    rw [rc, rd, cr]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
      rcases (gluing.fiber z x).mp hzx with he | ⟨_, he⟩ | ⟨_, he⟩
      · exact (Set.disjoint_left.mp hd hx (he ▸ hz)).elim
      · exact (hab (he ▸ hx)).elim
      · exact congrArg gluing.quotientMap he
    · intro hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨⟨a.val, mem_connectedComponent, rfl⟩,
        ⟨b.val, mem_connectedComponent, gluing.seam.symm⟩⟩
  have hu : range c'.path ∪ range d'.path =
      gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val) := by
    rw [rc, rd, Set.image_union]
  have ho : c'.right ∈ interior (range c'.path ∪ range d'.path) := by
    rw [hu, gluing.seam_image_open.interior_eq, cr]
    exact ⟨a.val, Or.inl mem_connectedComponent, rfl⟩
  obtain ⟨e, el, er, em⟩ := c'.exists_join d' hj hi ho
  have he : range e.path = gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val) := by
    rw [← hu, e.range_eq, em, el, er, c'.range_eq, d'.range_eq, ← hj]
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨e, he.symm, ?_⟩
  rw [el, er, cl, dr]
  have hma : (h.mate a).val ≠ a.val := fun he => h.mate_ne a (Subtype.ext he)
  have hmab : (h.mate a).val ≠ b.val := fun he => hn (Subtype.ext he)
  have hmb : (h.mate b).val ≠ b.val := fun he => h.mate_ne b (Subtype.ext he)
  have hmba : (h.mate b).val ≠ a.val := by
    intro he
    apply hn
    have hh := congrArg h.mate (Subtype.ext he)
    simpa only [h.mate_mate] using hh.symm
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    obtain ⟨hxB, hxa, hxb⟩ := (gluing.boundary_iff x).mp hy
    rcases hx with hx | hx
    · have hp : x ∈ ({a.val, (h.mate a).val} : Set M) := by
        have hp : x ∈ connectedComponent a.val ∩ B := ⟨hx, hxB⟩
        rwa [h.arc_boundary a, h.arc_right] at hp
      rcases hp with he | he
      · exact (hxa he).elim
      · exact Or.inl (congrArg gluing.quotientMap he)
    · have hp : x ∈ ({b.val, (h.mate b).val} : Set M) := by
        have hp : x ∈ connectedComponent b.val ∩ B := ⟨hx, hxB⟩
        rwa [h.arc_boundary b, h.arc_right] at hp
      rcases hp with he | he
      · exact (hxb he).elim
      · exact Or.inr (congrArg gluing.quotientMap he)
  · rintro (rfl | rfl)
    · exact ⟨⟨(h.mate a).val, Or.inl (h.mate_mem a), rfl⟩,
        (gluing.boundary_iff _).mpr ⟨(h.mate a).property, hma, hmab⟩⟩
    · exact ⟨⟨(h.mate b).val, Or.inr (h.mate_mem b), rfl⟩,
        (gluing.boundary_iff _).mpr ⟨(h.mate b).property, hmba, hmb⟩⟩

end Wormholes.SmoothOne.Glue

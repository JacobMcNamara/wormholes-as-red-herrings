module

public import Wormholes.SmoothQuotientShapeBase
public import Wormholes.SmoothQuotientShapeCloseSplit

/-! # Closing an interval component produces a two-arc loop -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)
  [CompactSpace M] [T2Space N]

/-- Identifying the two boundary endpoints of an embedded interval closes it into a loop. -/
theorem loop_of_arc (c : ChartArc M) (hl : c.left = a.val) (hr : c.right = b.val)
    (hd : Set.range c.path ∩ B = {a.val, b.val}) : Loop C (gluing.quotientMap '' Set.range c.path) := by
  obtain ⟨l, r, hleft, hjoin, hright, hcover, hmeet, hnR, hnL, hLm, hRm⟩ := c.exists_split
  have ha : a.val ∉ c.middle := hl ▸ c.left_notMem
  have hb : b.val ∉ c.middle := hr ▸ c.right_notMem
  have hla : a.val ∉ l.middle := fun hx ↦ ha (hLm hx)
  have hlb : b.val ∉ l.middle := fun hx ↦ hb (hLm hx)
  have hra : a.val ∉ r.middle := fun hx ↦ ha (hRm hx)
  have hrb : b.val ∉ r.middle := fun hx ↦ hb (hRm hx)
  have hLinj : Set.InjOn gluing.quotientMap (Set.range l.path) :=
    gluing.injOn_of_away_right (hr ▸ hnR)
  have hRinj : Set.InjOn gluing.quotientMap (Set.range r.path) :=
    gluing.injOn_of_away_left (hl ▸ hnL)
  let L := gluing.mapArc l hLinj hla hlb
  let R := gluing.mapArc r hRinj hra hrb
  have hclose : gluing.quotientMap r.right = gluing.quotientMap l.left := by
    rw [hright, hr, hleft, hl]
    exact gluing.seam.symm
  refine ⟨L, R, congrArg gluing.quotientMap hjoin, hclose, ?_, ?_, ?_⟩
  · change Set.range (gluing.mapArc l hLinj hla hlb).path ∩
      Set.range (gluing.mapArc r hRinj hra hrb).path =
        {(gluing.mapArc l hLinj hla hlb).left, (gluing.mapArc l hLinj hla hlb).right}
    rw [gluing.mapArc_range, gluing.mapArc_range, gluing.mapArc_left, gluing.mapArc_right]
    ext y
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
      rcases (gluing.fiber x z).mp (hxy.trans hzy.symm) with he | ⟨hxa, _⟩ | ⟨hxb, _⟩
      · have hxmeet : x ∈ Set.range l.path ∩ Set.range r.path :=
          ⟨hx, he.symm ▸ hz⟩
        have hxr : x = l.right := by simpa only [hmeet, Set.mem_singleton_iff] using hxmeet
        exact Or.inr (hxy.symm.trans (congrArg gluing.quotientMap hxr))
      · exact Or.inl (hxy.symm.trans
          (congrArg gluing.quotientMap (hxa.trans (hleft.trans hl).symm)))
      · exact (hnR (hr.symm ▸ (hxb ▸ hx))).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨l.left, ⟨_, rfl⟩, rfl⟩, ⟨r.right, ⟨_, rfl⟩, hclose⟩⟩
      · exact ⟨⟨l.right, ⟨_, rfl⟩, rfl⟩,
          ⟨r.left, ⟨_, rfl⟩, congrArg gluing.quotientMap hjoin.symm⟩⟩
  · change gluing.quotientMap '' Set.range c.path =
      Set.range (gluing.mapArc l hLinj hla hlb).path ∪ Set.range (gluing.mapArc r hRinj hra hrb).path
    rw [gluing.mapArc_range, gluing.mapArc_range, ← image_union, hcover]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨hB, hna, hnb⟩ := (gluing.boundary_iff x).mp hy
    have he : x = a.val ∨ x = b.val := by
      have hxB : x ∈ Set.range c.path ∩ B := ⟨hx, hB⟩
      simpa only [hd, Set.mem_insert_iff, Set.mem_singleton_iff] using hxB
    exact he.elim hna hnb

/-- Self-gluing a paired boundary component produces a loop with no boundary. -/
theorem loop_of_mate (h : Classified B) (he : h.mate a = b) :
    Loop C (gluing.quotientMap '' connectedComponent b.val) := by
  have hr : (h.arc a).right = b.val :=
    (h.arc_right a).trans (congrArg Subtype.val he)
  have hd : Set.range (h.arc a).path ∩ B = {a.val, b.val} := by
    rw [h.arc_range, h.arc_boundary, hr]
  have hc : connectedComponent b.val = connectedComponent a.val :=
    (connectedComponent_eq (show b.val ∈ connectedComponent a.val from
      by simpa only [he] using h.mate_mem a)).symm
  rw [hc, ← h.arc_range a]
  exact gluing.loop_of_arc (h.arc a) (h.arc_left a) hr hd

end Wormholes.SmoothOne.Glue

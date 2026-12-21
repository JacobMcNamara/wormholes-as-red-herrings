module

public import Wormholes.SmoothQuotientShapeBase

/-! # Components disjoint from the identified endpoints -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)
  [CompactSpace M] [T2Space N]

omit [CompactSpace M] [T2Space N] in
theorem image_boundary_of_away {D : Set M} (ha : a.val ∉ D) (hb : b.val ∉ D) :
    (gluing.quotientMap '' D) ∩ C = gluing.quotientMap '' (D ∩ B) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, ((gluing.boundary_iff x).mp hy).1⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (gluing.boundary_iff x).mpr
      ⟨hxB, fun he => ha (he ▸ hx), fun he => hb (he ▸ hx)⟩⟩

theorem segment_away {D : Set M} (hs : Segment B D)
    (ha : a.val ∉ D) (hb : b.val ∉ D) : Segment C (gluing.quotientMap '' D) := by
  obtain ⟨c, rfl, hc⟩ := hs
  let d := gluing.mapArc c (gluing.injOn_of_away_left ha)
    (fun hm => ha (Set.image_subset_range _ _ hm))
    (fun hm => hb (Set.image_subset_range _ _ hm))
  refine ⟨d, (gluing.mapArc_range ..).symm, ?_⟩
  rw [gluing.image_boundary_of_away ha hb, hc]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

theorem loop_away {D : Set M} (hs : Loop B D)
    (ha : a.val ∉ D) (hb : b.val ∉ D) : Loop C (gluing.quotientMap '' D) := by
  obtain ⟨c, d, hcd, hdc, hi, rfl, hdis⟩ := hs
  have hac : a.val ∉ range c.path := fun hx => ha (Or.inl hx)
  have hbc : b.val ∉ range c.path := fun hx => hb (Or.inl hx)
  have had : a.val ∉ range d.path := fun hx => ha (Or.inr hx)
  have hbd : b.val ∉ range d.path := fun hx => hb (Or.inr hx)
  let c' := gluing.mapArc c (gluing.injOn_of_away_left hac)
    (fun hm => hac (Set.image_subset_range _ _ hm))
    (fun hm => hbc (Set.image_subset_range _ _ hm))
  let d' := gluing.mapArc d (gluing.injOn_of_away_left had)
    (fun hm => had (Set.image_subset_range _ _ hm))
    (fun hm => hbd (Set.image_subset_range _ _ hm))
  refine ⟨c', d', congrArg gluing.quotientMap hcd, congrArg gluing.quotientMap hdc, ?_, ?_, ?_⟩
  · change range (gluing.mapArc ..).path ∩ range (gluing.mapArc ..).path = _
    rw [gluing.mapArc_range, gluing.mapArc_range,
      ← (gluing.injOn_of_away_left ha).image_inter subset_union_left subset_union_right, hi]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  · change gluing.quotientMap '' _ = range (gluing.mapArc ..).path ∪ range (gluing.mapArc ..).path
    rw [gluing.mapArc_range, gluing.mapArc_range, Set.image_union]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    exact Set.disjoint_left.mp hdis hx ((gluing.boundary_iff x).mp hy).1

end Wormholes.SmoothOne.Glue

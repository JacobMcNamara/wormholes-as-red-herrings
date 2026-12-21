module

public import Wormholes.SmoothGluePartsBase
public import Wormholes.SmoothGluePartsTopology

/-! # Closed components retained or created by endpoint gluing -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)
  [CompactSpace M] [T2Space N] [Finite (ConnectedComponents M)]

theorem closedPart_component (c : ClosedPart B) {x : M} (hx : x ∈ c.points) :
    connectedComponent (gluing.quotientMap x) = gluing.quotientMap '' c.points := by
  have ha : a.val ∉ connectedComponent x := by
    rw [c.component_of_mem hx]
    exact fun ha => Set.disjoint_left.mp c.property ha a.property
  have hb : b.val ∉ connectedComponent x := by
    rw [c.component_of_mem hx]
    exact fun hb => Set.disjoint_left.mp c.property hb b.property
  rw [gluing.component_away x ha hb, c.component_of_mem hx]

/-- Every pre-existing closed component survives the identification. -/
def closedMap (c : ClosedPart B) : ClosedPart C :=
  ⟨ConnectedComponents.mk (gluing.quotientMap (part_nonempty c.val).choose), by
    rw [part_mk, gluing.closedPart_component c (part_nonempty c.val).choose_spec]
    exact gluing.closedPart_image_disjoint c⟩

@[simp] theorem closedMap_points (c : ClosedPart B) :
    (gluing.closedMap c).points = gluing.quotientMap '' c.points := by
  change part (ConnectedComponents.mk (gluing.quotientMap (part_nonempty c.val).choose)) = _
  rw [part_mk, gluing.closedPart_component c (part_nonempty c.val).choose_spec]

theorem closedMap_injective : Function.Injective gluing.closedMap := by
  intro c d he
  have hp := congrArg ClosedPart.points he
  rw [gluing.closedMap_points, gluing.closedMap_points] at hp
  have hs := congrArg (Set.preimage gluing.quotientMap) hp
  rw [gluing.closedPart_saturated, gluing.closedPart_saturated] at hs
  exact Subtype.ext (part_injective hs)

omit [CompactSpace M] [Finite (ConnectedComponents M)] in
theorem seam_component_boundary (h : Classified B) (he : h.mate a = b) :
    connectedComponent b.val ∩ B = {a.val, b.val} := by
  have hc : connectedComponent a.val = connectedComponent b.val :=
    connectedComponent_eq (by simpa only [he] using h.mate_mem a)
  simpa only [hc, h.arc_right, he] using h.arc_boundary a

theorem seamPart_component (h : Classified B) (he : h.mate a = b) :
    connectedComponent (gluing.quotientMap b.val) = gluing.quotientMap '' connectedComponent b.val := by
  have hc : connectedComponent a.val = connectedComponent b.val :=
    connectedComponent_eq (by simpa only [he] using h.mate_mem a)
  rw [← gluing.seam, gluing.component_seam, hc, Set.union_self]

omit [CompactSpace M] [T2Space N] [Finite (ConnectedComponents M)] in
theorem seamPart_disjoint (h : Classified B) (he : h.mate a = b) :
    Disjoint (gluing.quotientMap '' connectedComponent b.val) C := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hy
  obtain ⟨hxB, hxa, hxb⟩ := (gluing.boundary_iff x).mp hy
  have hh : x ∈ ({a.val, b.val} : Set M) := seam_component_boundary h he ▸ ⟨hx, hxB⟩
  exact hh.elim hxa hxb

/-- The interval closed by identifying its paired endpoints becomes a new
closed component. -/
def closedNew (h : Classified B) (he : h.mate a = b) : ClosedPart C :=
  ⟨ConnectedComponents.mk (gluing.quotientMap b.val), by
    rw [part_mk, gluing.seamPart_component h he]
    exact gluing.seamPart_disjoint h he⟩

@[simp] theorem closedNew_points (h : Classified B) (he : h.mate a = b) :
    (gluing.closedNew h he).points = gluing.quotientMap '' connectedComponent b.val := by
  change part (ConnectedComponents.mk (gluing.quotientMap b.val)) = _
  rw [part_mk, gluing.seamPart_component h he]

theorem closedNew_ne_closedMap (h : Classified B) (he : h.mate a = b)
    (c : ClosedPart B) : gluing.closedNew h he ≠ gluing.closedMap c := by
  intro hh
  have hp := congrArg ClosedPart.points hh
  rw [gluing.closedNew_points, gluing.closedMap_points] at hp
  have hm : gluing.quotientMap b.val ∈ gluing.quotientMap '' c.points := hp ▸ ⟨b.val, mem_connectedComponent,
    rfl⟩
  have hb : b.val ∈ c.points := gluing.closedPart_saturated c ▸ hm
  exact Set.disjoint_left.mp c.property hb b.property

private theorem closedMap_surj_of_disjoint (d : ClosedPart C) {x : M}
    (hx : gluing.quotientMap x ∈ d.points) (hd : Disjoint (connectedComponent x) B) :
    ∃ c : ClosedPart B, gluing.closedMap c = d := by
  let c : ClosedPart B := ⟨ConnectedComponents.mk x, by rwa [part_mk]⟩
  refine ⟨c, Subtype.ext (part_injective ?_)⟩
  change (gluing.closedMap c).points = d.points
  rw [gluing.closedMap_points]
  exact (gluing.closedPart_component c (by
    change x ∈ part (ConnectedComponents.mk x)
    rw [part_mk]
    exact mem_connectedComponent)).symm.trans
    (d.component_of_mem hx)

/-- Gluing endpoints from different interval components preserves the
closed-component index set. -/
def closedSame (h : Classified B) (hn : h.mate a ≠ b) : ClosedPart B ≃ ClosedPart C :=
  Equiv.ofBijective gluing.closedMap ⟨gluing.closedMap_injective, by
    intro d
    obtain ⟨y, hy⟩ := part_nonempty d.val
    obtain ⟨x, rfl⟩ := gluing.onto y
    rcases gluing.component_boundary_cases h x (gluing.source_boundary_subset d hy) with hd | ⟨he, _⟩
    · exact gluing.closedMap_surj_of_disjoint d hy hd
    · exact (hn he).elim⟩

@[simp] theorem closedSame_points (h : Classified B) (hn : h.mate a ≠ b)
    (c : ClosedPart B) : (gluing.closedSame h hn c).points = gluing.quotientMap '' c.points :=
  gluing.closedMap_points c

/-- Gluing the two endpoints of one interval adds exactly its new circle
to the pre-existing closed components. -/
def closedExtra (h : Classified B) (he : h.mate a = b) :
    Option (ClosedPart B) ≃ ClosedPart C :=
  Equiv.ofBijective (Option.elim · (gluing.closedNew h he) gluing.closedMap) (by
    constructor
    · intro c d hh
      cases c with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (gluing.closedNew_ne_closedMap h he d hh).elim
      | some c =>
        cases d with
        | none => exact (gluing.closedNew_ne_closedMap h he c hh.symm).elim
        | some d => exact congrArg some (gluing.closedMap_injective hh)
    · intro d
      obtain ⟨y, hy⟩ := part_nonempty d.val
      obtain ⟨x, rfl⟩ := gluing.onto y
      rcases gluing.component_boundary_cases h x (gluing.source_boundary_subset d hy) with hd | ⟨_, hc⟩
      · obtain ⟨c, rfl⟩ := gluing.closedMap_surj_of_disjoint d hy hd
        exact ⟨some c, rfl⟩
      · refine ⟨none, Subtype.ext (part_injective ?_)⟩
        change part (ConnectedComponents.mk (gluing.quotientMap b.val)) = d.points
        rw [part_mk]
        have hb : b.val ∈ connectedComponent x := hc.symm ▸ mem_connectedComponent
        exact (connectedComponent_eq (gluing.cont.mapsTo_connectedComponent x hb)).symm.trans
          (d.component_of_mem hy))

@[simp] theorem closedExtra_some_points (h : Classified B) (he : h.mate a = b)
    (c : ClosedPart B) : (gluing.closedExtra h he (some c)).points = gluing.quotientMap '' c.points :=
  gluing.closedMap_points c

@[simp] theorem closedExtra_none_points (h : Classified B) (he : h.mate a = b) :
    (gluing.closedExtra h he none).points = gluing.quotientMap '' connectedComponent b.val :=
  gluing.closedNew_points h he

end Wormholes.SmoothOne.Glue

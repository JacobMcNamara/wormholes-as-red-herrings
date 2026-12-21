module

public import Wormholes.SmoothGlueBase

/-! # Boundary tests for closed components after endpoint identification -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B}

theorem ClosedPart.component_of_mem (c : ClosedPart B) {x : M} (hx : x ∈ c.points) :
    connectedComponent x = c.points :=
  (part_mk x).symm.trans (congrArg part (show ConnectedComponents.mk x = c.val from hx))

namespace Glue

variable (gluing : Glue B C a b)

theorem closedPart_saturated (c : ClosedPart B) :
    gluing.quotientMap ⁻¹' (gluing.quotientMap '' c.points) = c.points := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    rcases (gluing.fiber y x).mp he with rfl | ⟨hya, _⟩ | ⟨hyb, _⟩
    · exact hy
    · exact (Set.disjoint_left.mp c.property (hya ▸ hy) a.property).elim
    · exact (Set.disjoint_left.mp c.property (hyb ▸ hy) b.property).elim
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem closedPart_image_disjoint (c : ClosedPart B) : Disjoint (gluing.quotientMap '' c.points) C := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hy
  exact Set.disjoint_left.mp c.property hx ((gluing.boundary_iff x).mp hy).1

/-- The only source boundary points in the preimage of a closed target
component are the two points being identified. -/
theorem source_boundary_subset (d : ClosedPart C) {x : M} (hx : gluing.quotientMap x ∈ d.points) :
    connectedComponent x ∩ B ⊆ {a.val, b.val} := by
  rintro y ⟨hy, hyB⟩
  by_cases hya : y = a.val
  · exact Or.inl hya
  by_cases hyb : y = b.val
  · exact Or.inr hyb
  have hf : gluing.quotientMap y ∈ d.points :=
    (d.component_of_mem hx) ▸ gluing.cont.mapsTo_connectedComponent x hy
  exact (Set.disjoint_left.mp d.property hf
    ((gluing.boundary_iff y).mpr ⟨hyB, hya, hyb⟩)).elim

include gluing in
/-- A classified source component with no surviving boundary is either
already closed, or is exactly the interval joining the seam points. -/
theorem component_boundary_cases (h : Classified B) (x : M)
    (hs : connectedComponent x ∩ B ⊆ {a.val, b.val}) :
    Disjoint (connectedComponent x) B ∨
      (h.mate a = b ∧ connectedComponent x = connectedComponent b.val) := by
  rcases h.shape x with hi | hl
  · obtain ⟨u, v, huv, he⟩ := hi.ends
    have hu : u ∈ connectedComponent x ∩ B := by rw [he]; exact Or.inl rfl
    have hv : v ∈ connectedComponent x ∩ B := by rw [he]; exact Or.inr rfl
    have hab : a.val ∈ connectedComponent x ∧ b.val ∈ connectedComponent x := by
      rcases hs hu with hua | hub <;> rcases hs hv with hva | hvb
      · exact (huv (hua.trans hva.symm)).elim
      · exact ⟨hua ▸ hu.1, hvb ▸ hv.1⟩
      · exact ⟨hva ▸ hv.1, hub ▸ hu.1⟩
      · exact (huv (hub.trans hvb.symm)).elim
    refine Or.inr ⟨(h.mate_iff a b).mpr ⟨gluing.ne.symm, ?_⟩, connectedComponent_eq hab.2⟩
    exact connectedComponent_eq hab.1 ▸ hab.2
  · exact Or.inl hl.disjoint

end Glue

end Wormholes.SmoothOne

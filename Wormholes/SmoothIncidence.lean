module

public import Wormholes.SmoothDecomposition

/-!
# Incident intervals can be counted in any chart spanning the cut
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace ChartArc
variable {F : Finset M} {a : ChartArc M}

theorem Piece.cuts_in_closure [T2Space M] (ha : a.Piece (↑F)) {v : M} (hv : v ∈ F) :
    v ∈ closure a.middle ↔ v = a.left ∨ v = a.right := by
  rw [a.closure_middle,range_eq]
  simp only [mem_union,mem_insert_iff,mem_singleton_iff]
  exact or_iff_right (fun h => ha.clear h hv)

end ChartArc

namespace Decomposition

variable (P : Decomposition M)

/-- The regions adjoining a point, counted without duplicate parametrizations. -/
def adjacent (v : M) := P.regions.filter (fun r => v ∈ closure r)

@[simp] theorem mem_adjacent {v : M} {r : Set M} :
    r ∈ P.adjacent v ↔ r ∈ P.regions ∧ v ∈ closure r := Finset.mem_filter

variable [T2Space M]

theorem in_chart {v : M} (r : Set M) (hr : r ∈ P.adjacent v) (a : ChartArc M)
    (hl : a.left ∈ P.cuts) (hu : a.right ∈ P.cuts)
    (hv : v ∈ interior (Set.range a.path)) :
    ∃ b ∈ a.subdivision P.cuts, b.middle = r := by
  obtain ⟨h,hvr⟩ := P.mem_adjacent.mp hr
  obtain ⟨x,hx,hxr⟩ := mem_closure_iff.mp hvr _ isOpen_interior hv
  have hm : x ∈ (⋃ b ∈ a.subdivision P.cuts, b.middle) := by
    rw [a.subdivision_cover _ hl hu]
    exact ⟨interior_subset hx,P.free h hxr⟩
  simp only [mem_iUnion] at hm
  obtain ⟨b,hb,hxb⟩ := hm
  have hp := a.piece_of_subdivision _ hb
  exact ⟨b,hb,(hp.component hxb).symm.trans (P.component h hxr)⟩

theorem adjacent_eq {v : M} (hv : v ∈ P.cuts) (a : ChartArc M)
    (hl : a.left ∈ P.cuts) (hu : a.right ∈ P.cuts)
    (hi : v ∈ interior (Set.range a.path)) :
    P.adjacent v = ((a.subdivision P.cuts).filter
      fun b => v = b.left ∨ v = b.right).image ChartArc.middle := by
  ext r
  constructor
  · intro hr
    obtain ⟨b,hb,rfl⟩ := P.in_chart r hr a hl hu hi
    have he := (a.piece_of_subdivision _ hb).cuts_in_closure hv
    exact Finset.mem_image.mpr
      ⟨b,Finset.mem_filter.mpr ⟨hb,he.mp (P.mem_adjacent.mp hr).2⟩,rfl⟩
  · intro hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hb
    have hp := a.piece_of_subdivision _ hs
    exact P.mem_adjacent.mpr ⟨P.mem_of_piece hp,(hp.cuts_in_closure hv).mpr he⟩

/-- The number of adjacent regions is independent of the chosen arcs when the cuts agree. -/
theorem same_adjacent {P' : Decomposition M} (h : P.cuts = P'.cuts) (v : M) :
    P.adjacent v = P'.adjacent v := by
  rw [adjacent,adjacent,P.same_cuts h]

end Decomposition

end Wormholes.SmoothOne

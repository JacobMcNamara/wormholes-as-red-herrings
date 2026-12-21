module

public import Wormholes.SmoothRegular

/-!
# Removing an interior cut by replacing its two intervals with one
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace Decomposition
variable (P : Decomposition M) (v : M)

/-- An embedded replacement for the two intervals meeting at a non-boundary cut. -/
structure Splice where
  leftRegion : Set M
  rightRegion : Set M
  chart : ChartArc M
  adj : P.adjacent v = {leftRegion,rightRegion}
  meet : closure leftRegion ∩ closure rightRegion = {v}
  piece : chart.Piece (↑(P.cuts.erase v))
  middle : chart.middle = leftRegion ∪ rightRegion ∪ {v}

namespace Splice

variable {P v} (J : P.Splice v)

def merge (t : Set M) := if v ∈ closure t then J.chart.middle else t

theorem rs : J.leftRegion ∈ P.adjacent v ∧ J.rightRegion ∈ P.adjacent v := by simp [J.adj]

theorem merge_leftRegion : J.merge J.leftRegion = J.chart.middle := by
  simp [merge,(P.mem_adjacent.mp J.rs.1).2]

theorem merge_rightRegion : J.merge J.rightRegion = J.chart.middle := by
  simp [merge,(P.mem_adjacent.mp J.rs.2).2]

theorem merge_contains {t : Set M} (ht : t ∈ P.regions) : t ⊆ J.merge t := by
  unfold merge
  split
  next hv =>
    have hm := P.mem_adjacent.mpr ⟨ht,hv⟩
    rw [J.adj,Finset.mem_insert,Finset.mem_singleton] at hm
    rw [J.middle]
    rcases hm with rfl|rfl <;> grind
  · exact subset_rfl

variable [T2Space M]

theorem merge_valid {t : Set M} (ht : t ∈ P.regions) :
    ∃ a : ChartArc M, a.Piece (↑(P.cuts.erase v)) ∧ a.middle = J.merge t := by
  unfold merge
  split
  · exact ⟨J.chart,J.piece,rfl⟩
  next hv =>
    obtain ⟨a,ha,rfl⟩ := P.valid _ ht
    rw [a.closure_middle,a.range_eq] at hv
    refine ⟨a,⟨Finset.mem_erase.mpr ⟨?_,ha.left⟩,Finset.mem_erase.mpr ⟨?_,ha.right⟩,
      fun _ hx hk => ha.clear hx (Finset.mem_of_mem_erase hk)⟩,rfl⟩
    · rintro rfl
      exact hv (Or.inr (Or.inl rfl))
    · rintro rfl
      exact hv (Or.inr (Or.inr rfl))

def result : Decomposition M where
  cuts := P.cuts.erase v
  regions := P.regions.image J.merge
  valid := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact J.merge_valid ht
  covers := by
    intro x hx
    by_cases he : x = v
    · subst x
      refine ⟨J.merge J.leftRegion,Finset.mem_image_of_mem _ (P.mem_adjacent.mp J.rs.1).1,?_⟩
      rw [J.merge_leftRegion,J.middle]
      exact Or.inr rfl
    obtain ⟨t,ht,hxt⟩ := P.covers x (fun h => hx (Finset.mem_erase.mpr ⟨he,h⟩))
    exact ⟨_,Finset.mem_image_of_mem J.merge ht,J.merge_contains ht hxt⟩

theorem closure_merge : closure J.chart.middle = closure J.leftRegion ∪ closure J.rightRegion := by
  rw [J.middle,closure_union,closure_union,isClosed_singleton.closure_eq]
  exact union_eq_self_of_subset_right
    (singleton_subset_iff.mpr (Or.inl (P.mem_adjacent.mp J.rs.1).2))

theorem adjacent_result (x : M) :
    J.result.adjacent x = (P.adjacent x).image J.merge := by
  ext u
  constructor
  · intro hu
    obtain ⟨hr,hx⟩ := J.result.mem_adjacent.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    by_cases hv : v ∈ closure t
    · have hm : J.merge t = J.chart.middle := by simp [merge,hv]
      rw [hm,J.closure_merge] at hx
      rcases hx with hx|hx
      · exact Finset.mem_image.mpr ⟨J.leftRegion,P.mem_adjacent.mpr
          ⟨(P.mem_adjacent.mp J.rs.1).1,hx⟩,J.merge_leftRegion.trans hm.symm⟩
      · exact Finset.mem_image.mpr ⟨J.rightRegion,P.mem_adjacent.mpr
          ⟨(P.mem_adjacent.mp J.rs.2).1,hx⟩,J.merge_rightRegion.trans hm.symm⟩
    · have hm : J.merge t = t := by simp [merge,hv]
      rw [hm] at hx
      exact Finset.mem_image_of_mem J.merge (P.mem_adjacent.mpr ⟨ht,hx⟩)
  · intro hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hr,hx⟩ := P.mem_adjacent.mp ht
    exact J.result.mem_adjacent.mpr
      ⟨Finset.mem_image_of_mem J.merge hr,closure_mono (J.merge_contains hr) hx⟩

end Splice
end Decomposition

end Wormholes.SmoothOne

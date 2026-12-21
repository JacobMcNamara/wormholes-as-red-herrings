module

public import Wormholes.SmoothCharts

/-!
# Endpoints and interiors of compact embedded arcs
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace ChartArc
variable (a : ChartArc M)

def left := a.path ⟨a.lo,le_rfl,a.lt.le⟩
def right := a.path ⟨a.hi,a.lt.le,le_rfl⟩
def middle := a.path '' {z | a.lo < z.val ∧ z.val < a.hi}

theorem left_ne_right : a.left ≠ a.right := by
  intro h
  exact a.lt.ne (congrArg Subtype.val (a.embedding.injective h))

@[simp] theorem path_mem_middle (x : Set.Icc a.lo a.hi) :
    a.path x ∈ a.middle ↔ a.lo < x.val ∧ x.val < a.hi :=
  a.embedding.injective.mem_set_image

@[simp] theorem left_notMem : a.left ∉ a.middle := by
  simp [left]

@[simp] theorem right_notMem : a.right ∉ a.middle := by
  simp [right]

theorem range_eq : Set.range a.path = a.middle ∪ {a.left,a.right} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rcases z.property.1.eq_or_lt with hz|hz
    · exact Or.inr (.inl (congrArg a.path (Subtype.ext hz.symm)))
    rcases z.property.2.eq_or_lt with hk|hk
    · exact Or.inr (.inr (congrArg a.path (Subtype.ext hk)))
    exact Or.inl ((a.path_mem_middle z).mpr ⟨hz,hk⟩)
  · rintro (⟨z,_,rfl⟩|h)
    · exact ⟨z,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl <;> exact ⟨_,rfl⟩

end ChartArc

end Wormholes.SmoothOne

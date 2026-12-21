module

public import Wormholes.SmoothCutsArc
public import Wormholes.SmoothArcTransport

/-! # Splitting an embedded arc into two nondegenerate subarcs -/

public section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {M : Type*} [TopologicalSpace M]

theorem exists_split (c : ChartArc M) :
    ∃ l r : ChartArc M,
      l.left = c.left ∧ l.right = r.left ∧ r.right = c.right ∧
      Set.range l.path ∪ Set.range r.path = Set.range c.path ∧
      Set.range l.path ∩ Set.range r.path = {l.right} ∧
      c.right ∉ Set.range l.path ∧ c.left ∉ Set.range r.path ∧
      l.middle ⊆ c.middle ∧ r.middle ⊆ c.middle := by
  obtain ⟨m, hl, hr⟩ := exists_between c.lt
  let l := c.restrict c.lo m le_rfl hl hr.le
  let r := c.restrict m c.hi hl.le hr le_rfl
  have hL (z : Icc c.lo c.hi) : c.path z ∈ Set.range l.path ↔ z.val ≤ m := by
    constructor
    · rintro ⟨v, hv⟩
      have he := congrArg Subtype.val (c.embedding.injective hv)
      exact he ▸ v.property.2
    · intro hz
      exact ⟨⟨z.val, z.property.1, hz⟩, rfl⟩
  have hR (z : Icc c.lo c.hi) : c.path z ∈ Set.range r.path ↔ m ≤ z.val := by
    constructor
    · rintro ⟨v, hv⟩
      have he := congrArg Subtype.val (c.embedding.injective hv)
      exact he ▸ v.property.1
    · intro hz
      exact ⟨⟨z.val, hz, z.property.2⟩, rfl⟩
  have hLs : Set.range l.path ⊆ Set.range c.path := c.restrict_range _ _ _ _ _
  have hRs : Set.range r.path ⊆ Set.range c.path := c.restrict_range _ _ _ _ _
  refine ⟨l, r, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm (Set.union_subset hLs hRs)
    rintro _ ⟨z, rfl⟩
    rcases le_total z.val m with hz | hz
    · exact Or.inl ((hL z).mpr hz)
    · exact Or.inr ((hR z).mpr hz)
  · ext x
    constructor
    · rintro ⟨hxL, hxR⟩
      obtain ⟨z, rfl⟩ := hLs hxL
      have hz : z.val = m := le_antisymm ((hL z).mp hxL) ((hR z).mp hxR)
      apply Set.mem_singleton_iff.mpr
      change c.path z = c.path ⟨m, hl.le, hr.le⟩
      exact congrArg c.path (Subtype.ext hz)
    · rintro rfl
      exact ⟨⟨⟨m, hl.le, le_rfl⟩, rfl⟩, ⟨⟨m, le_rfl, hr.le⟩, rfl⟩⟩
  · change c.path ⟨c.hi, c.lt.le, le_rfl⟩ ∉ Set.range l.path
    rw [hL]
    exact not_le.mpr hr
  · change c.path ⟨c.lo, le_rfl, c.lt.le⟩ ∉ Set.range r.path
    rw [hR]
    exact not_le.mpr hl
  · rw [show l.middle = c.path '' {z | c.lo < z.val ∧ z.val < m} from
      c.restrict_middle _ _ _ _ _]
    rintro _ ⟨z, hz, rfl⟩
    exact (c.path_mem_middle z).mpr ⟨hz.1, hz.2.trans hr⟩
  · rw [show r.middle = c.path '' {z | m < z.val ∧ z.val < c.hi} from
      c.restrict_middle _ _ _ _ _]
    rintro _ ⟨z, hz, rfl⟩
    exact (c.path_mem_middle z).mpr ⟨hl.trans hz.1, hz.2⟩

end Wormholes.SmoothOne.ChartArc

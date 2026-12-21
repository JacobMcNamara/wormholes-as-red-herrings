module

public import Wormholes.SmoothArcEnds

/-! # Restricting an embedded interval arc -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {M : Type*} [TopologicalSpace M]

theorem middle_open (a : ChartArc M) : IsOpen a.middle := a.open_middle

theorem submiddle_open (a : ChartArc M) (l r : ℝ) (hl : a.lo ≤ l) (hr : r ≤ a.hi) :
    IsOpen (a.path '' {z | l < z.val ∧ z.val < r}) := by
  have ho : IsOpen {z : Icc a.lo a.hi | l < z.val ∧ z.val < r} :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  obtain ⟨U,hU,he⟩ := a.embedding.isInducing.isOpen_iff.mp ho
  have hset : a.path '' {z | l < z.val ∧ z.val < r} = U ∩ a.middle := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨show a.path z ∈ U from (Set.ext_iff.mp he z).mpr hz,
        ⟨z,⟨hl.trans_lt hz.1,hz.2.trans_le hr⟩,rfl⟩⟩
    · rintro ⟨hx,z,_,rfl⟩
      exact ⟨z,(Set.ext_iff.mp he z).mp hx,rfl⟩
  rw [hset]
  exact hU.inter a.middle_open

/-- Restriction to a nondegenerate closed subinterval. -/
def restrict (a : ChartArc M) (l r : ℝ)
    (hl : a.lo ≤ l) (hlr : l < r) (hr : r ≤ a.hi) : ChartArc M where
  lo := l
  hi := r
  lt := hlr
  path := a.path.comp ⟨fun z => ⟨z.val,hl.trans z.property.1,z.property.2.trans hr⟩,
    continuous_subtype_val.subtype_mk _⟩
  embedding := by
    apply a.embedding.comp
    apply (IsEmbedding.of_comp_iff
      (g := fun z : Icc a.lo a.hi => z.val) IsEmbedding.subtypeVal).mp
    exact IsEmbedding.subtypeVal
  open_middle := by
    have he : (fun z : Icc l r => a.path ⟨z.val,hl.trans z.property.1,z.property.2.trans hr⟩) ''
        {z | l < z.val ∧ z.val < r} = a.path '' {z | l < z.val ∧ z.val < r} := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z.val,hl.trans z.property.1,z.property.2.trans hr⟩,hz,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z.val,hz.1.le,hz.2.le⟩,hz,rfl⟩
    change IsOpen ((fun z : Icc l r =>
      a.path ⟨z.val,hl.trans z.property.1,z.property.2.trans hr⟩) '' _)
    rw [he]
    exact a.submiddle_open l r hl hr

@[simp] theorem restrict_left (a : ChartArc M) (l r : ℝ)
    (hl : a.lo ≤ l) (hlr : l < r) (hr : r ≤ a.hi) :
    (a.restrict l r hl hlr hr).left = a.path ⟨l,hl,hlr.le.trans hr⟩ := rfl

@[simp] theorem restrict_right (a : ChartArc M) (l r : ℝ)
    (hl : a.lo ≤ l) (hlr : l < r) (hr : r ≤ a.hi) :
    (a.restrict l r hl hlr hr).right = a.path ⟨r,hl.trans hlr.le,hr⟩ := rfl

theorem restrict_middle (a : ChartArc M) (l r : ℝ)
    (hl : a.lo ≤ l) (hlr : l < r) (hr : r ≤ a.hi) :
    (a.restrict l r hl hlr hr).middle = a.path '' {z | l < z.val ∧ z.val < r} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,hl.trans z.property.1,z.property.2.trans hr⟩,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,hz.1.le,hz.2.le⟩,hz,rfl⟩

end Wormholes.SmoothOne.ChartArc

module

public import Wormholes.SmoothLoopTransportSign
public import Wormholes.SmoothLoopTransportGlue

/-! # Two-arc holonomy detects the existence of a section -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology
open scoped Classical

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {π : E → M} (hp : IsQuotientCoveringMap π ℤˣ)
  [T2Space M]

/-- Positive two-arc holonomy glues the marked arc lifts to a section. -/
theorem hasSection_of_loopSign_eq_one (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right})
    (h : a.loopSign hp b hab hba s t = 1) :
    HasSection π (Set.range a.path ∪ Set.range b.path) := by
  let tb : π ⁻¹' {b.left} := ⟨t.val, t.property.trans hab⟩
  let sb : π ⁻¹' {b.right} := ⟨s.val, s.property.trans hba.symm⟩
  let r := a.sign hp s t
  let tb' := relabelLift hp r tb
  let f := a.lift hp s
  let g := b.lift hp tb'
  have hb : b.sign hp tb' sb = 1 := by
    have he := transportSign_relabel_signs hp b.traverse tb sb r 1
    simp only [relabelLift_one, mul_one] at he
    exact he.trans h
  have hfg : ∀ x (hx : x ∈ Set.range a.path) (hy : x ∈ Set.range b.path),
      f ⟨x, hx⟩ = g ⟨x, hy⟩ := by
    intro x hx hy
    have hm : x ∈ ({a.left, a.right} : Set M) := hi ▸ ⟨hx, hy⟩
    rcases hm with hxl | hxr
    · subst x
      have hbpoint : (⟨a.left, hy⟩ : Set.range b.path) = ⟨b.right, ⟨_, rfl⟩⟩ :=
        Subtype.ext hba.symm
      change a.lift hp s _ = b.lift hp tb' _
      rw [a.lift_left hp s, hbpoint, b.lift_right hp tb' sb, hb, one_smul]
    · have hxr : x = a.right := hxr
      subst x
      have hbpoint : (⟨a.right, hy⟩ : Set.range b.path) = ⟨b.left, ⟨_, rfl⟩⟩ :=
        Subtype.ext hab
      change a.lift hp s _ = b.lift hp tb' _
      rw [a.lift_right hp s t, hbpoint, b.lift_left hp tb']
      rfl
  obtain ⟨F, hFa, hFb⟩ := exists_closed_union_lift a.range_closed b.range_closed f g hfg
  refine ⟨F, fun z => ?_⟩
  rcases z.property with hz | hz
  · change π (F ⟨z.val, Or.inl hz⟩) = z.val
    rw [hFa]
    exact a.lift_over hp s ⟨z.val, hz⟩
  · change π (F ⟨z.val, Or.inr hz⟩) = z.val
    rw [hFb]
    exact b.lift_over hp tb' ⟨z.val, hz⟩

/-- Two arcs meeting exactly at their two endpoints have positive holonomy
if and only if the covering has a continuous section over their union. -/
theorem loopSign_eq_one_iff (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.loopSign hp b hab hba s t = 1 ↔
      HasSection π (Set.range a.path ∪ Set.range b.path) :=
  ⟨a.hasSection_of_loopSign_eq_one hp b hab hba hi s t,
    a.loopSign_eq_one_of_section hp b hab hba s t⟩

/-- Negative holonomy is precisely the obstruction to a section. -/
theorem loopSign_eq_neg_one_iff (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.loopSign hp b hab hba s t = -1 ↔
      ¬ HasSection π (Set.range a.path ∪ Set.range b.path) := by
  rw [← a.loopSign_eq_one_iff hp b hab hba hi s t]
  rcases Int.units_eq_one_or (a.loopSign hp b hab hba s t) with h | h <;> simp [h]

/-- An intrinsic computation of the sign from the restricted covering alone. -/
theorem loopSign_eq_ite (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.loopSign hp b hab hba s t =
      if HasSection π (Set.range a.path ∪ Set.range b.path) then 1 else -1 := by
  by_cases h : HasSection π (Set.range a.path ∪ Set.range b.path)
  · simp only [h, ↓reduceIte]
    exact (a.loopSign_eq_one_iff hp b hab hba hi s t).mpr h
  · simp only [h, ↓reduceIte]
    exact (a.loopSign_eq_neg_one_iff hp b hab hba hi s t).mpr h

/-- The sign depends only on the covered union, not on the chosen two arcs,
their orientations, parametrizations, cut points, or endpoint lifts. -/
theorem loopSign_eq_of_union (a b c d : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hcd : c.right = d.left) (hdc : d.right = c.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (hj : Set.range c.path ∩ Set.range d.path = {c.left, c.right})
    (hu : Set.range a.path ∪ Set.range b.path = Set.range c.path ∪ Set.range d.path)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right})
    (v : π ⁻¹' {c.left}) (w : π ⁻¹' {c.right}) :
    a.loopSign hp b hab hba s t = c.loopSign hp d hcd hdc v w := by
  have he : a.loopSign hp b hab hba s t = 1 ↔ c.loopSign hp d hcd hdc v w = 1 := by
    rw [a.loopSign_eq_one_iff hp b hab hba hi s t,
      c.loopSign_eq_one_iff hp d hcd hdc hj v w, hu]
  rcases Int.units_eq_one_or (a.loopSign hp b hab hba s t) with h | h
  · exact h.trans (he.mp h).symm
  · have hn : c.loopSign hp d hcd hdc v w ≠ 1 := by
      intro h'
      have := he.mpr h'
      simp [h] at this
    exact h.trans ((Int.units_eq_one_or _).resolve_left hn).symm

end Wormholes.SmoothOne.ChartArc

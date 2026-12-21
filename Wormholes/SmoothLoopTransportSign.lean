module

public import Wormholes.SmoothLoopTransportBase

/-! # Marked two-arc holonomy and continuous sections -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {π : E → M} (hp : IsQuotientCoveringMap π ℤˣ)

/-- Traverse the two arcs in succession to form a loop. -/
def loopPath (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left) :
    Path a.left a.left := a.traverse.trans (b.traverse.cast hab hba.symm)

theorem loopPath_range (a b : ChartArc M) (hab : a.right = b.left)
    (hba : b.right = a.left) :
    Set.range (a.loopPath b hab hba) ⊆ Set.range a.path ∪ Set.range b.path := by
  rw [loopPath, Path.trans_range, Path.cast_coe]
  exact Set.union_subset_union a.traverse_range b.traverse_range

/-- The product of the two arc transport signs, using arbitrary endpoint lifts. -/
def loopSign (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) : ℤˣ :=
  a.sign hp s t * b.sign hp ⟨t.val, t.property.trans hab⟩
    ⟨s.val, s.property.trans hba.symm⟩

theorem loopSign_eq_transport (a b : ChartArc M) (hab : a.right = b.left)
    (hba : b.right = a.left) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.loopSign hp b hab hba s t = transportSign hp (a.loopPath b hab hba) s s := by
  rw [loopPath, transportSign_trans hp a.traverse _ s t s,
    transportSign_cast]
  rfl

/-- Neither endpoint lift affects two-arc holonomy. -/
theorem loopSign_independent_of_lifts (a b : ChartArc M) (hab : a.right = b.left)
    (hba : b.right = a.left) (s s' : π ⁻¹' {a.left}) (t t' : π ⁻¹' {a.right}) :
    a.loopSign hp b hab hba s t = a.loopSign hp b hab hba s' t' := by
  rw [a.loopSign_eq_transport hp b hab hba s t,
    a.loopSign_eq_transport hp b hab hba s' t']
  exact transportSign_loop_independent hp _ s s'

/-- A section on the union makes two-arc holonomy positive. This direction
does not require the arcs to intersect only at their endpoints. -/
theorem loopSign_eq_one_of_section (a b : ChartArc M) (hab : a.right = b.left)
    (hba : b.right = a.left) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right})
    (h : HasSection π (Set.range a.path ∪ Set.range b.path)) :
    a.loopSign hp b hab hba s t = 1 := by
  obtain ⟨f, hf⟩ := h
  have hx : a.left ∈ Set.range a.path ∪ Set.range b.path := Or.inl ⟨_, rfl⟩
  let s' : π ⁻¹' {a.left} := ⟨f ⟨a.left, hx⟩, hf _⟩
  rw [a.loopSign_eq_transport hp b hab hba s t,
    transportSign_loop_independent hp (a.loopPath b hab hba) s s']
  exact transportSign_section hp f hf _ (a.loopPath_range b hab hba) hx hx

end Wormholes.SmoothOne.ChartArc

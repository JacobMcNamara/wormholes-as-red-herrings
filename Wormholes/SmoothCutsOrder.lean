module

public import Mathlib

/-! # Bracketing a point by a finite ordered set -/

public section

namespace Wormholes.SmoothOne

/-- The closest cut below and above a point leave no cuts strictly between them. -/
theorem finset_bracket {α : Type*} [LinearOrder α] (F : Finset α) (x : α)
    (hx : x ∉ F) (hl : ∃ l ∈ F, l < x) (hr : ∃ r ∈ F, x < r) :
    ∃ l ∈ F, ∃ r ∈ F, l < x ∧ x < r ∧ ∀ y ∈ F, y ≤ l ∨ r ≤ y := by
  obtain ⟨l,hl,hlx,hmax⟩ := Finset.exists_next_left hl
  obtain ⟨r,hr,hxr,hmin⟩ := Finset.exists_next_right hr
  refine ⟨l,hl,r,hr,hlx,hxr,?_⟩
  intro y hy
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  rcases lt_or_gt_of_ne hyx with he | he
  · exact Or.inl (hmax y hy he)
  · exact Or.inr (hmin y hy he)

end Wormholes.SmoothOne

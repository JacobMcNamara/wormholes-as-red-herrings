module

public import Mathlib

/-!
# Simple loops obtained from two embedded paths
-/

public section

namespace Wormholes.SmoothOne

open Set
open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] {x y : M}

private theorem pathTrans_cross (p : Path x y) (q : Path y x)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hi : Set.range p ∩ Set.range q ⊆ {x, y})
    (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2)
    (heq : p.trans q s = p.trans q t) : s = 0 ∧ t = 1 := by
  let u : unitInterval := ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩
  let v : unitInterval := ⟨2 * t - 1,
    unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.2.2⟩⟩
  have hpq : p u = q v := by
    simpa only [Path.trans_apply, dite_eq_left hs, dite_eq_right ht] using heq
  have hc : p u = x ∨ p u = y := by
    exact hi ⟨⟨u, rfl⟩, ⟨v, hpq.symm⟩⟩
  rcases hc with hx | hy
  · have hu := congrArg (fun r : unitInterval => (r : ℝ))
      (hp (hx.trans p.source.symm))
    have hv := congrArg (fun r : unitInterval => (r : ℝ))
      (hq ((hpq.symm.trans hx).trans q.target.symm))
    change 2 * (s : ℝ) = 0 at hu
    change 2 * (t : ℝ) - 1 = 1 at hv
    exact ⟨Subtype.ext (by change (s : ℝ) = 0; linarith),
      Subtype.ext (by change (t : ℝ) = 1; linarith)⟩
  · have hv := congrArg (fun r : unitInterval => (r : ℝ))
      (hq ((hpq.symm.trans hy).trans q.source.symm))
    change 2 * (t : ℝ) - 1 = 0 at hv
    exfalso
    exact ht (by linarith)

/-- If two embedded paths meet only at their opposite endpoints, their
concatenation has only the repetition forced by closing the loop. -/
theorem pathTrans_eq_cases (p : Path x y) (q : Path y x)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hi : Set.range p ∩ Set.range q ⊆ {x, y}) (s t : unitInterval)
    (heq : p.trans q s = p.trans q t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · left
      rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs, dite_eq_left ht] at heq
      have hval := congrArg (fun r : unitInterval => (r : ℝ)) (hp heq)
      apply Subtype.ext
      dsimp only at hval
      linarith
    · exact Or.inr (Or.inl (pathTrans_cross p q hp hq hi s t hs ht heq))
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · obtain ⟨ht0, hs1⟩ := pathTrans_cross p q hp hq hi t s ht hs heq.symm
      exact Or.inr (Or.inr ⟨hs1, ht0⟩)
    · left
      rw [Path.trans_apply, Path.trans_apply, dite_eq_right hs, dite_eq_right ht] at heq
      have hval := congrArg (fun r : unitInterval => (r : ℝ)) (hq heq)
      apply Subtype.ext
      dsimp only at hval
      linarith

end Wormholes.SmoothOne

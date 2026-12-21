module

public import EuclideanSemigroup.Midpoint
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# A regularity criterion for positive Hankel kernels

For a function `F` whose positive-time sums `F (s+t)` are the inner
products of a family of vectors, an upper bound on one interval is
equivalent to continuity on the whole positive ray. The vectors need
no regularity in time, and their Hilbert space can be nonseparable.
-/

public section

open Set

namespace EuclideanSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ℝ → ℂ} {v : ℝ → E}
  (gram : ∀ s t : ℝ, 0 < s → 0 < t → inner ℂ (v s) (v t) = F (s+t))

include gram

theorem hankel_value {t : ℝ} (ht : 0 < t) :
    F t = (‖v (t/2)‖^2 : ℝ) := by
  have h := gram (t/2) (t/2) (half_pos ht) (half_pos ht)
  rw [add_halves, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  exact h.symm

theorem hankel_midpoint (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (F ((s+t)/2)).re ≤ ((F s).re + (F t).re)/2 := by
  have h := sq_nonneg ‖v (s/2) - v (t/2)‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (v (s/2)),
    norm_sq_eq_re_inner (𝕜 := ℂ) (v (t/2)), gram _ _ (half_pos hs) (half_pos hs),
    gram _ _ (half_pos hs) (half_pos ht), gram _ _ (half_pos ht) (half_pos ht),
    add_halves, add_halves, ← add_div] at h
  simp only [RCLike.re_eq_complex_re] at h
  linarith

/-- The interval may depend on the family. No bound near zero is required. -/
theorem hankel_continuous_iff :
    ContinuousOn F (Ioi 0) ↔
      ∃ a b M : ℝ, 0 < a ∧ a < b ∧ ∀ t ∈ Ioo a b, (F t).re ≤ M := by
  constructor
  · intro h
    have hc : ContinuousOn (fun t => (F t).re) (Icc 1 2) :=
      Complex.continuous_re.comp_continuousOn (h.mono (fun _ ht => one_pos.trans_le ht.1))
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨1,2,M,one_pos,one_lt_two,fun t ht =>
      hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
  · intro h
    have hc := continuousOn_Ioi_of_midpoint_bound (f := fun t => (F t).re)
      (hankel_midpoint gram) h
    refine (Complex.continuous_ofReal.comp_continuousOn hc).congr ?_
    intro t ht
    simp only [Function.comp_apply, hankel_value gram ht, Complex.ofReal_re]

end EuclideanSemigroup

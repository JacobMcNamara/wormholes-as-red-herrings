module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# A scalar criterion from continuous functional calculus

If two disjoint continuous functions of a self-adjoint element cannot
both give nonzero elements, its spectrum consists of at most one point.
The element is therefore scalar.
-/

@[expose] public section

namespace SuperHilbert

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [TopologicalSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

theorem scalar_of_disjoint_cfc (a : A) (ha : IsSelfAdjoint a)
    (h : ∀ f g : ℝ → ℝ, cfc f a * cfc g a = 0 → cfc f a = 0 ∨ cfc g a = 0) :
    ∃ r : ℝ, a = algebraMap ℝ A r := by
  by_cases hs : (spectrum ℝ a).Nonempty
  · obtain ⟨r,hr⟩ := hs
    refine ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton a r ?_ ha⟩
    intro s hs
    change s = r
    by_contra hne
    let f (x : ℝ) := max (|x - r| - |x - s|) 0
    let g (x : ℝ) := max (|x - s| - |x - r|) 0
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have hfg : (fun x => f x * g x) = (0 : ℝ → ℝ) := by
      funext x
      rcases le_total |x - r| |x - s| with hl | hl
      · simp only [f, max_eq_right (sub_nonpos.mpr hl), zero_mul, Pi.zero_apply]
      · simp only [g, max_eq_right (sub_nonpos.mpr hl), mul_zero, Pi.zero_apply]
    have hz : cfc f a * cfc g a = 0 := by
      rw [← cfc_mul f g a hf.continuousOn hg.continuousOn, hfg, cfc_zero]
    rcases h f g hz with hf0 | hg0
    · have hs0 := eqOn_of_cfc_eq_cfc (hf0.trans (cfc_zero ℝ a).symm)
        hf.continuousOn continuousOn_const ha hs
      exact hne (by simpa [f, sub_eq_zero] using hs0)
    · have hr0 := eqOn_of_cfc_eq_cfc (hg0.trans (cfc_zero ℝ a).symm)
        hg.continuousOn continuousOn_const ha hr
      exact hne (by simpa [g, sub_eq_zero, eq_comm] using hr0)
  · exact ⟨0, CFC.eq_algebraMap_of_spectrum_subset_singleton a 0
      (fun x hx => (hs ⟨x,hx⟩).elim) ha⟩

end SuperHilbert

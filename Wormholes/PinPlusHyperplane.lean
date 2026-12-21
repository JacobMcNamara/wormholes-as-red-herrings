module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal transformations from unit hyperplane reflections

A unit vector determines the reflection in its orthogonal complement.
These reflections generate the orthogonal group, including in dimension
zero where the group consists only of the identity.
-/

public section

namespace Wormholes.PinPlus

open Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem hyperplane_det (n : V) (hn : ‖n‖ = 1) :
    LinearMap.det ((ℝ ∙ n)ᗮ.reflection.toLinearMap) = -1 := by
  have h : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton h, pow_one]

omit [FiniteDimensional ℝ V] in
theorem hyperplane_apply (n : V) (hn : ‖n‖ = 1) (v : V) :
    (ℝ ∙ n)ᗮ.reflection v = v - (2 * inner ℝ n v) • n := by
  rw [reflection_orthogonal_apply, reflection_singleton_apply, neg_sub, hn]
  simp [two_smul, two_mul, add_smul]

theorem surjective_of_reflections {G : Type*} [Group G] (f : G →* (V ≃ₗᵢ[ℝ] V))
    (h : ∀ n : V, ‖n‖ = 1 → ∃ x, f x = (ℝ ∙ n)ᗮ.reflection) : Function.Surjective f := by
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← LinearIsometryEquiv.reflections_generate]
  rw [Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  by_cases hv : v = 0
  · subst v
    refine ⟨1, ?_⟩
    rw [map_one]
    apply LinearIsometryEquiv.ext
    intro x
    exact (reflection_mem_subspace_eq_self (K := (ℝ ∙ (0 : V))ᗮ) (x := x) (by simp)).symm
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]
    obtain ⟨x, hx⟩ := h _ hu
    exact ⟨x, hx.trans (congrArg (fun K : Submodule ℝ V => Kᗮ.reflection)
      (span_singleton_smul_eq (inv_ne_zero hnorm).isUnit v))⟩

end Wormholes.PinPlus

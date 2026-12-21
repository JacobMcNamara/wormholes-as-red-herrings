module

public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Complex.Basic

/-!
# Strong limits dominated by an approximate identity

Pointwise difference estimates transfer the Cauchy property of an approximate
identity to a family of operators. Completeness of the target gives a limit
on each vector. The original pointwise bound controls the norm of the limit.
-/

public section

open Filter
open scoped Topology

namespace Wormholes

variable {ι H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- A dominated family with dominated pairwise differences converges strongly
to an operator with the same bound. The filter can be any nontrivial filter. -/
theorem exists_strongLimit_of_dominated (l : Filter ι) [l.NeBot]
    (S : ι → H →L[ℂ] H) (T : ι → H →L[ℂ] K) (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ x, Tendsto (fun i => S i x) l (𝓝 x))
    (hT : ∀ i x, ‖T i x‖ ≤ M * ‖S i x‖)
    (hdiff : ∀ i j x, ‖T i x - T j x‖ ≤ M * ‖S i x - S j x‖) :
    ∃ U : H →L[ℂ] K, ‖U‖ ≤ M ∧ ∀ x, Tendsto (fun i => T i x) l (𝓝 (U x)) := by
  have hlim (x : H) : ∃ y, Tendsto (fun i => T i x) l (𝓝 y) := by
    rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff',
      tendsto_uniformity_iff_dist_tendsto_zero]
    have hs := (hS x).cauchy_map
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero] at hs
    simp only [dist_eq_norm] at hs ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p : ι × ι => hdiff p.1 p.2 x) ?_
    simpa only [mul_zero] using hs.const_mul M
  choose U hU using hlim
  let F : H →ₗ[ℂ] K :=
    { toFun := U
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hU (x + y))
        simpa only [map_add] using (hU x).add (hU y)
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (hU (a • x))
        simpa only [map_smul, RingHom.id_apply] using (hU x).const_smul a }
  have hb (x : H) : ‖F x‖ ≤ M * ‖x‖ :=
    le_of_tendsto_of_tendsto (hU x).norm ((hS x).norm.const_mul M)
      (Eventually.of_forall fun i => hT i x)
  exact ⟨F.mkContinuous M hb, F.mkContinuous_norm_le hM hb, hU⟩

end Wormholes

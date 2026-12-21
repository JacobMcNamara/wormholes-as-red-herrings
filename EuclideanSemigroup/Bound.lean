module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Normed.Operator.Dense
import Mathlib.Tactic.Linarith

/-!
# The analytic cylinder bound

For a self-adjoint semigroup, a uniform bound on `[1, 2]` implies a uniform
bound near zero by repeated squaring. Tau Ceti's dense-set criterion then
extends strong convergence at zero to every vector. Only positive times enter
the hypotheses.
-/

public section

open Filter Set
open scoped Topology

namespace EuclideanSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A self-adjoint semigroup need only be locally bounded away from zero to
have a uniform norm bound on lengths `0 < t ≤ 1`. -/
theorem cylinder_norm_bound_of_bounded_away
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hbounded : ∃ M : ℝ, ∀ t ∈ Icc (1 : ℝ) 2, ‖T t‖ ≤ M) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t, 0 < t → t ≤ 1 → ‖T t‖ ≤ M := by
  obtain ⟨M, hM⟩ := hbounded
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  have hstep (t : ℝ) (ht : 0 < t) : ‖T t‖ ≤ max 1 ‖T (2 * t)‖ := by
    have hsquare : ‖T (2 * t)‖ = ‖T t‖ ^ 2 := by
      rw [two_mul, hadd t t ht ht, (hsa t ht).norm_mul_self]
    by_cases hsmall : ‖T t‖ ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    · have hlarge : 1 < ‖T t‖ := lt_of_not_ge hsmall
      have hle : ‖T t‖ ≤ ‖T (2 * t)‖ := by rw [hsquare]; nlinarith
      exact hle.trans (le_max_right _ _)
  have hdyadic (t : ℝ) (ht : 0 < t) (n : ℕ) :
      ‖T t‖ ≤ max 1 ‖T ((2 : ℝ) ^ n * t)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ih.trans
      apply max_le (le_max_left _ _)
      rw [pow_succ', mul_assoc]
      exact hstep ((2 : ℝ) ^ n * t) (by positivity)
  intro t ht ht1
  have hinv : (1 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).mpr (by simpa using ht1)
  obtain ⟨n, hnle, hnlt⟩ := exists_nat_pow_near hinv (by norm_num : (1 : ℝ) < 2)
  have hlow : 1 < (2 : ℝ) ^ (n + 1) * t := (div_lt_iff₀ ht).mp hnlt
  have hupper : (2 : ℝ) ^ (n + 1) * t ≤ 2 := by
    have hbase : (2 : ℝ) ^ n * t ≤ 1 := (le_div_iff₀ ht).mp hnle
    rw [pow_succ]
    nlinarith
  exact (hdyadic t ht (n + 1)).trans
    (max_le_max_left 1 (hM _ ⟨hlow.le, hupper⟩))

/-- Strong convergence on a dense set extends to all vectors for a
self-adjoint positive-length semigroup bounded on `[1,2]`. In particular,
the theorem assumes no bound on the operator norms as the length tends to
zero. -/
theorem cylinder_strong_tendsto_of_dense
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hbounded : ∃ M : ℝ, ∀ t ∈ Icc (1 : ℝ) 2, ‖T t‖ ≤ M)
    {D : Set H} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)) :
    ∀ x : H, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨M, _, hbound⟩ := cylinder_norm_bound_of_bounded_away T hadd hsa hbounded
  refine ContinuousLinearMap.tendsto_apply_of_dense hD (f := T)
    (g := ContinuousLinearMap.id ℂ H) (C := M) ?_ hconv
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with t ht hlt
  exact hbound t ht hlt.le

/-- Norm continuity for positive cylinder lengths supplies the away-from-zero
bound used above, by compactness of `[1,2]`. -/
theorem cylinder_strong_tendsto_of_dense_of_norm_continuous
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hcontinuous : ContinuousOn T (Ioi (0 : ℝ)))
    {D : Set H} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)) :
    ∀ x : H, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x) := by
  apply cylinder_strong_tendsto_of_dense T hadd hsa ?_ hD hconv
  have hnorm : ContinuousOn (fun t => ‖T t‖) (Icc (1 : ℝ) 2) :=
    (hcontinuous.mono (by intro t ht; exact lt_of_lt_of_le zero_lt_one ht.1)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hnorm
  exact ⟨M, fun t ht => hM (mem_image_of_mem _ ht)⟩

end EuclideanSemigroup

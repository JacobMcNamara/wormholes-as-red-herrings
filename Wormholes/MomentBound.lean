module

public import Mathlib

/-!
# A moment bound for extending representations

A bounded nonnegative log-convex sequence is nonincreasing. Applied to
`d (U^[n] y)`, this upgrades norm contractivity of `U` to contractivity for
any nonnegative seminorm-like function `d` with a norm bound and the indicated
moment inequality. The first result requires no linearity of `U` or `d`.
The scaled version assumes only absolute homogeneity in addition.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- A real sequence with nondecreasing first differences and bounded above
cannot increase at its first step. -/
theorem first_le_of_convex_bounded_sequence (a : ℕ → ℝ)
    (hconvex : ∀ n, 2 * a (n + 1) ≤ a n + a (n + 2))
    (hbounded : ∃ B : ℝ, ∀ n, a n ≤ B) : a 1 ≤ a 0 := by
  by_contra hnot
  have hdelta : 0 < a 1 - a 0 := sub_pos.mpr (lt_of_not_ge hnot)
  have hdiff (n : ℕ) : a 1 - a 0 ≤ a (n + 1) - a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := hconvex n
      change a 1 - a 0 ≤ a (n + 2) - a (n + 1)
      linarith
  have hlinear (n : ℕ) : a 0 + (n : ℝ) * (a 1 - a 0) ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := hdiff n
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - a 0) / (a 1 - a 0))
  have hbig := (div_lt_iff₀ hdelta).mp hn
  have hlow := hlinear n
  have hupp := hB n
  linarith

/-- Nonnegative log-convex sequences are ordinarily convex, so an
upper-bounded such sequence cannot increase at its first step. -/
theorem first_le_of_nonneg_logConvex_bounded (a : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (hbounded : ∃ B : ℝ, ∀ n, a n ≤ B) : a 1 ≤ a 0 := by
  apply first_le_of_convex_bounded_sequence a ?_ hbounded
  intro n
  have hsquare : (2 * a (n + 1)) ^ 2 ≤ (a n + a (n + 2)) ^ 2 := by
    have hl := hlog n
    nlinarith [sq_nonneg (a n - a (n + 2))]
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) (hnonneg (n + 1)))
    (add_nonneg (hnonneg n) (hnonneg (n + 2)))).mp hsquare

/-- Every upper-bounded nonnegative log-convex real sequence is antitone. -/
theorem antitone_of_nonneg_logConvex_bounded (a : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (hbounded : ∃ B : ℝ, ∀ n, a n ≤ B) : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  apply first_le_of_nonneg_logConvex_bounded (fun k => a (n + k))
  · exact fun k => hnonneg (n + k)
  · intro k
    simpa only [Nat.add_assoc] using hlog (n + k)
  · obtain ⟨B, hB⟩ := hbounded
    exact ⟨B, fun k => hB (n + k)⟩

/-- A norm-contractive map is contractive for a nonnegative norm-bounded
function satisfying the moment/log-convexity inequality along its orbits.
Neither the map nor the function is assumed linear. -/
theorem moment_contraction {E : Type*} [SeminormedAddCommGroup E]
    (d : E → ℝ) (hd : ∀ y, 0 ≤ d y) (C : ℝ)
    (hbound : ∀ y, d y ≤ C * ‖y‖)
    (U : E → E) (hcontract : ∀ y, ‖U y‖ ≤ ‖y‖)
    (hmoment : ∀ y, d (U y) ^ 2 ≤ d y * d (U (U y))) :
    ∀ y, d (U y) ≤ d y := by
  intro y
  have hnorm (n : ℕ) : ‖U^[n] y‖ ≤ ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hcontract _).trans ih
  let a : ℕ → ℝ := fun n => d (U^[n] y)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => hd _
  have ha_log : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    intro n
    simpa only [a, Function.iterate_succ_apply'] using hmoment (U^[n] y)
  have ha_bound : ∃ B : ℝ, ∀ n, a n ≤ B := by
    refine ⟨max C 0 * ‖y‖, ?_⟩
    intro n
    exact (hbound _).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans <|
        mul_le_mul_of_nonneg_left (hnorm n) (le_max_right C 0)
  simpa only [a, Function.iterate_one, Function.iterate_zero, id_eq] using
    first_le_of_nonneg_logConvex_bounded a ha_nonneg ha_log ha_bound

/-- A bounded linear operator satisfying the moment inequality is bounded
by the same constant for every nonnegative, absolutely homogeneous,
norm-bounded function. No triangle inequality for `d` is assumed. -/
theorem moment_bound_of_opNorm_le
    {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (d : E → ℝ) (hd : ∀ y, 0 ≤ d y) (C : ℝ)
    (hbound : ∀ y, d y ≤ C * ‖y‖)
    (hhom : ∀ (c : 𝕜) y, d (c • y) = ‖c‖ * d y)
    (U : E →L[𝕜] E) (M : ℝ) (hM : 0 ≤ M) (hUM : ‖U‖ ≤ M)
    (hmoment : ∀ y, d (U y) ^ 2 ≤ d y * d (U (U y))) :
    ∀ y, d (U y) ≤ M * d y := by
  by_cases hzero : M = 0
  · subst M
    intro y
    have hnorm : ‖U y‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      exact ((U.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hUM (norm_nonneg y))).trans_eq (zero_mul _)
    simpa only [hnorm, mul_zero, zero_mul] using hbound (U y)
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
  let c : 𝕜 := ((M⁻¹ : ℝ) : 𝕜)
  have hc : ‖c‖ = M⁻¹ := by
    change ‖((M⁻¹ : ℝ) : 𝕜)‖ = M⁻¹
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hMpos)]
  let V : E →L[𝕜] E := c • U
  have hVnorm : ∀ y, ‖V y‖ ≤ ‖y‖ := by
    intro y
    change ‖c • U y‖ ≤ ‖y‖
    rw [norm_smul, hc]
    calc
      M⁻¹ * ‖U y‖ ≤ M⁻¹ * (M * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          ((U.le_opNorm y).trans (mul_le_mul_of_nonneg_right hUM (norm_nonneg y)))
          (inv_nonneg.mpr hM)
      _ = ‖y‖ := by rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
  have hVone (y : E) : d (V y) = M⁻¹ * d (U y) := by
    change d (c • U y) = _
    rw [hhom, hc]
  have hVtwo (y : E) : d (V (V y)) = (M⁻¹) ^ 2 * d (U (U y)) := by
    change d (c • U (c • U y)) = _
    rw [map_smul, hhom, hhom, hc]
    ring
  have hVmoment : ∀ y, d (V y) ^ 2 ≤ d y * d (V (V y)) := by
    intro y
    rw [hVone, hVtwo]
    convert mul_le_mul_of_nonneg_left (hmoment y) (sq_nonneg M⁻¹) using 1 <;> ring
  intro y
  have hres := moment_contraction d hd C hbound V hVnorm hVmoment y
  rw [hVone, inv_mul_eq_div] at hres
  simpa only [mul_comm] using (div_le_iff₀ hMpos).mp hres

end Wormholes

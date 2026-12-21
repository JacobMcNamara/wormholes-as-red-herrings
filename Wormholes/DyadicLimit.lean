module

public import Mathlib

/-!
# Dyadic iterates of a self-adjoint contraction

Even iterates of a self-adjoint contraction converge strongly on each vector.
The proof uses decreasing squared norms and the self-adjoint inner-product
identity, without a spectral decomposition. Odd iterates and the exponents
`2^n - 1` then converge as well.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Even iterates of a self-adjoint contraction converge on every vector. -/
theorem tendsto_even_iterates (U : H →L[ℂ] H) (hU : IsSelfAdjoint U)
    (hcontract : ‖U‖ ≤ 1) (x : H) :
    ∃ y, Tendsto (fun n : ℕ => (U^[2 * n]) x) atTop (𝓝 y) := by
  let d : ℕ → ℝ := fun n => ‖(U^[n]) x‖ ^ 2
  have hnorm (z : H) : ‖U z‖ ≤ ‖z‖ := by
    calc
      ‖U z‖ ≤ ‖U‖ * ‖z‖ := U.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hcontract (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [d]
    rw [Function.iterate_succ_apply']
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnorm _)
  have hbdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have hlim := tendsto_atTop_ciInf hd hbdd
  have hsym (a b : H) : inner ℂ (U a) b = inner ℂ a (U b) := hU.isSymmetric a b
  have hshift (n : ℕ) (a b : H) :
      inner ℂ ((U^[n]) a) b = inner ℂ a ((U^[n]) b) := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hsym, ih,
        ← Function.iterate_succ_apply]
  have hinner (n m : ℕ) :
      inner ℂ ((U^[2 * n]) x) ((U^[2 * m]) x) =
        inner ℂ ((U^[n + m]) x) ((U^[n + m]) x) := by
    rw [hshift, ← Function.iterate_add_apply, hshift, ← Function.iterate_add_apply]
    congr 2
    omega
  have hdist (n m : ℕ) :
      ‖(U^[2 * n]) x - (U^[2 * m]) x‖ ^ 2 =
        d (2 * n) + d (2 * m) - 2 * d (n + m) := by
    rw [norm_sub_sq (𝕜 := ℂ), hinner, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.re_ofReal_pow]
    dsimp only [d]
    ring
  have hc : CauchySeq (fun n : ℕ => (U^[2 * n]) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε ^ 2 / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hn' := hN (2 * n) (by omega)
    have hm' := hN (2 * m) (by omega)
    have hlower : (⨅ k, d k) ≤ d (n + m) := ciInf_le hbdd _
    rw [Real.dist_eq] at hn' hm'
    have huppern := (abs_lt.mp hn').2
    have hupperm := (abs_lt.mp hm').2
    rw [dist_eq_norm]
    have hsq := hdist n m
    have hnonneg := norm_nonneg ((U^[2 * n]) x - (U^[2 * m]) x)
    nlinarith
  exact cauchySeq_tendsto_of_complete hc

/-- The dyadic sequence with exponent `2^n - 1` converges on each vector. -/
theorem tendsto_dyadic_iterates (U : H →L[ℂ] H) (hU : IsSelfAdjoint U)
    (hcontract : ‖U‖ ≤ 1) (x : H) :
    ∃ y, Tendsto (fun n : ℕ => (U^[2 ^ n - 1]) x) atTop (𝓝 y) := by
  obtain ⟨y, hy⟩ := tendsto_even_iterates U hU hcontract x
  have hodd : Tendsto (fun n : ℕ => (U^[2 * n + 1]) x) atTop (𝓝 (U y)) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      U.continuous.continuousAt.tendsto.comp hy
  have hindex : Tendsto (fun n : ℕ => 2 ^ n - 1) atTop atTop := by
    apply (tendsto_sub_atTop_nat 1).comp
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  refine ⟨U y, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  have hexp (n : ℕ) : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    have hn : 0 < 2 ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega
  simpa only [Function.comp_def, hexp] using hodd.comp hindex

/-- The dyadic limit belongs to the fixed space of the square of the operator. -/
theorem tendsto_dyadic_iterates_fixed (U : H →L[ℂ] H) (hU : IsSelfAdjoint U)
    (hcontract : ‖U‖ ≤ 1) (x : H) :
    ∃ y, Tendsto (fun n : ℕ => (U^[2 ^ n - 1]) x) atTop (𝓝 y) ∧ U (U y) = y := by
  obtain ⟨y, hy⟩ := tendsto_even_iterates U hU hcontract x
  have hshifted : Tendsto (fun n : ℕ => U (U ((U^[2 * n]) x))) atTop (𝓝 y) := by
    convert hy.comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp only [Function.comp_def, Nat.mul_add, Nat.mul_one, Function.iterate_succ_apply']
  have hfixed : U (U y) = y :=
    tendsto_nhds_unique ((U.continuous.comp U.continuous).tendsto y |>.comp hy) hshifted
  have hodd : Tendsto (fun n : ℕ => (U^[2 * n + 1]) x) atTop (𝓝 (U y)) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      U.continuous.continuousAt.tendsto.comp hy
  have hindex : Tendsto (fun n : ℕ => 2 ^ n - 1) atTop atTop := by
    apply (tendsto_sub_atTop_nat 1).comp
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  refine ⟨U y, (tendsto_add_atTop_iff_nat 1).mp ?_, congrArg U hfixed⟩
  have hexp (n : ℕ) : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    have hn : 0 < 2 ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega
  simpa only [Function.comp_def, hexp] using hodd.comp hindex

end Wormholes

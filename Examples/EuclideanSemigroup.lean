module

import EuclideanSemigroup

/-!
# From dense joint range to dense range at every positive time

A self-adjoint semigroup can have dense range at every positive time
without any of its operators being invertible. Density of the union of
the ranges suffices if the semigroup is norm continuous at positive times.
-/

open EuclideanSemigroup

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hc : ContinuousOn T (Set.Ioi 0)) (hd : Dense (cylinderJointRange T))
    (t : ℝ) (ht : 0 < t) : (T t).range.topologicalClosure = ⊤ := by
  have hzero := (cylinder_strong_tendsto_iff_dense_jointRange T hadd hsa hc).mpr hd
  have hi := injective T hadd hsa hzero t ht
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
    (hsa t ht).adjoint_eq, LinearMap.ker_eq_bot.mpr hi, Submodule.bot_orthogonal_eq_top]

/-!
## A one-time norm bound controls energy

The exponential law alone allows negative energies. On a joint eigenvector
it suffices to bound the norm at time one to obtain a nonnegative energy.
Convergence at zero is required only on that vector.
-/

open Filter
open scoped Topology

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (x : H) (hx : x ≠ 0)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = (T s).comp (T t))
    (hzero : Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x))
    (heig : ∀ t, 0 < t → ∃ μ : ℂ, T t x = μ • x)
    (hbound : ‖T 1‖ ≤ 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t, 0 < t → T t x = (Real.exp (-t * E) : ℂ) • x := by
  obtain ⟨E, hE⟩ := exists_energy_of_joint_eigenvector T x hx hsa hadd hzero heig
  refine ⟨E, ?_, hE⟩
  have h := (T 1).le_of_opNorm_le hbound x
  rw [hE 1 zero_lt_one, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  simpa using Real.exp_le_one_iff.mp (le_of_mul_le_mul_right h (norm_pos_iff.mpr hx))

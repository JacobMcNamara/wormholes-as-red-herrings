module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Injectivity at positive times

For a self-adjoint semigroup tending strongly to the identity at zero,
the kernel at a positive time agrees with the kernels at all dyadic
subdivisions. A vector in that kernel must therefore be zero.
-/

public section

open Filter
open scoped Topology

namespace EuclideanSemigroup

/-- Each positive-time operator is injective. The value at zero is arbitrary. -/
theorem injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hzero : ∀ x, Tendsto (fun s => T s x) (𝓝[>] 0) (𝓝 x))
    (t : ℝ) (ht : 0 < t) :
    Function.Injective (T t) := by
  have hhalf (s : ℝ) (hs : 0 < s) : (T s).ker = (T (s / 2)).ker := by
    have h := (T (s / 2)).ker_adjoint_comp_self
    rw [(hsa _ (half_pos hs)).adjoint_eq, ← ContinuousLinearMap.mul_def,
      ← hadd _ _ (half_pos hs) (half_pos hs), add_halves] at h
    exact h
  have hpos : 0 < (1 / 2 : ℝ) := by norm_num
  have hk (n : ℕ) : (T (t * (1 / 2) ^ n)).ker = (T t).ker := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div, ← hhalf _ (mul_pos ht (pow_pos hpos n)), ih]
  have hd : Tendsto (fun n : ℕ => t * (1 / 2) ^ n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => mul_pos ht (pow_pos hpos n)⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le (by norm_num)).const_mul t
  intro x y hxy
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((hzero (x - y)).comp hd)
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  change x - y ∈ (T (t * (1 / 2) ^ n)).ker
  rw [hk]
  change T t (x - y) = 0
  rw [map_sub, hxy, sub_self]

end EuclideanSemigroup

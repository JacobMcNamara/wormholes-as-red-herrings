module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy of a joint eigenvector of a self-adjoint semigroup

The eigenvalue at positive time is the squared norm ratio obtained
from the half-time operator. Its limit at zero is one, so repeated
doubling gives strict positivity everywhere. The logarithm then
extends by differences to a continuous additive function on the line.
No value of the operator at zero or at negative times is used.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace EuclideanSemigroup

private theorem pos_of_mul_on_positive (a : ℝ → ℝ)
    (hm : ∀ s t, 0 < s → 0 < t → a (s + t) = a s * a t)
    (h0 : Tendsto a (𝓝[>] 0) (𝓝 1)) : ∀ t, 0 < t → 0 < a t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a t := h0.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hd (n : ℕ) (t : ℝ) (ht : 0 < t) (h : t < 2 ^ n * u) : 0 < a t := by
    induction n generalizing t with
    | zero => exact hu' ⟨ht, by simpa using h⟩
    | succ n ih =>
      rw [pow_succ'] at h
      have hhalf := ih (t / 2) (half_pos ht) (by linarith)
      rw [← add_halves t, hm _ _ (half_pos ht) (half_pos ht)]
      exact mul_pos hhalf hhalf
  intro t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / u) (show (1 : ℝ) < 2 by norm_num)
  exact hd n t ht ((div_lt_iff₀ hu).mp hn)

/-- Extend an additive function of positive lengths by taking differences. -/
private theorem linear_of_add_on_positive (g : ℝ → ℝ)
    (ha : ∀ s t, 0 < s → 0 < t → g (s + t) = g s + g t)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ t, 0 < t → g t = t * g 1 := by
  let b (t : ℝ) := |t| + 1
  have hb (t : ℝ) : 0 < b t := by unfold b; linarith [abs_nonneg t]
  have hc (t : ℝ) : 0 < b t + t := by unfold b; linarith [neg_le_abs t]
  let d (t : ℝ) := g (b t + t) - g (b t)
  have hdiff (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : d (u - v) = g u - g v := by
    have h := congrArg g (show b (u - v) + (u - v) + v = b (u - v) + u by ring)
    rw [ha _ _ (hc _) hv, ha _ _ (hb _) hu] at h
    unfold d
    linarith
  let L : ℝ →+ ℝ :=
    { toFun := d
      map_zero' := by simp [d]
      map_add' := by
        intro s t
        have h := hdiff _ _ (add_pos (hc s) (hc t)) (add_pos (hb s) (hb t))
        rw [show b s + s + (b t + t) - (b s + b t) = s + t by ring,
          ha _ _ (hc s) (hc t), ha _ _ (hb s) (hb t)] at h
        exact h.trans (by unfold d; ring) }
  have hL (t : ℝ) (ht : 0 < t) : L t = g t := by
    change g (b t + t) - g (b t) = g t
    rw [ha _ _ (hb _) ht, add_sub_cancel_left]
  have hright : Tendsto L (𝓝[>] 0) (𝓝 0) :=
    h0.congr' (Eventually.mono self_mem_nhdsWithin fun t ht => (hL t ht).symm)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.neg
    · exact Eventually.mono self_mem_nhdsWithin fun t ht => neg_pos.mpr ht
  have hcont : Continuous L := by
    apply continuous_of_continuousAt_zero
    rw [continuousAt_iff_continuous_left'_right']
    unfold ContinuousWithinAt
    rw [map_zero]
    exact ⟨by simpa only [Function.comp_def, map_neg, neg_neg, neg_zero] using
      (hright.comp hneg).neg, hright⟩
  intro t ht
  simpa only [smul_eq_mul, mul_one, hL t ht, hL 1 zero_lt_one] using map_real_smul L hcont t 1

/-- On a nonzero joint eigenvector the eigenvalues are exponentials of a
single real energy. Convergence at zero is required only on that vector. -/
theorem exists_energy_of_joint_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : ℝ → H →L[ℂ] H) (x : H) (hx : x ≠ 0)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = (T s).comp (T t))
    (hzero : Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x))
    (heig : ∀ t, 0 < t → ∃ μ : ℂ, T t x = μ • x) :
    ∃ energy : ℝ, ∀ t, 0 < t → T t x = (Real.exp (-t * energy) : ℂ) • x := by
  let a (t : ℝ) := ‖T (t / 2) x‖ ^ 2 / ‖x‖ ^ 2
  have he (t : ℝ) (ht : 0 < t) : T t x = (a t : ℂ) • x := by
    obtain ⟨μ, hμ⟩ := heig t ht
    have ht' := half_pos ht
    have hs : T t = (T (t / 2)).comp (T (t / 2)) :=
      (congrArg T (add_halves t)).symm.trans (hadd _ _ ht' ht')
    have h : inner ℂ x (μ • x) = inner ℂ (T (t / 2) x) (T (t / 2) x) := by
      rw [← hμ, hs, ContinuousLinearMap.comp_apply]
      exact ((T (t / 2)).adjoint_inner_left (T (t / 2) x) x).symm.trans
        (by rw [(hsa _ ht').adjoint_eq])
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have ha : μ = (a t : ℂ) := by
      unfold a
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
      exact (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))).mpr h
    rw [hμ, ha]
  have hm (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : a (s + t) = a s * a t := by
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ hx
    change (a (s + t) : ℂ) • x = ((a s * a t : ℝ) : ℂ) • x
    rw [← he _ (add_pos hs ht), hadd _ _ hs ht, ContinuousLinearMap.comp_apply,
      he t ht, map_smul, he s hs, smul_smul, Complex.ofReal_mul, mul_comm]
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.div_const 2
    · exact Eventually.mono self_mem_nhdsWithin fun t ht => half_pos ht
  have h0 : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    have hh := ((hzero.comp hhalf).norm.pow 2).div_const (‖x‖ ^ 2)
    rw [div_self hn] at hh
    exact hh
  have hp := pos_of_mul_on_positive a hm h0
  have hlog := linear_of_add_on_positive (fun t => Real.log (a t))
    (fun s t hs ht => by
      rw [hm s t hs ht, Real.log_mul (hp s hs).ne' (hp t ht).ne'])
    (by simpa using h0.log one_ne_zero)
  refine ⟨-Real.log (a 1), fun t ht => ?_⟩
  rw [neg_mul_neg, ← hlog t ht, Real.exp_log (hp t ht), he t ht]

end EuclideanSemigroup

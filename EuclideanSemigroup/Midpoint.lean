module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity from a bound on one interval

A midpoint convex function on the positive ray which is bounded above on
one nonempty open subinterval is continuous at all positive times. This
one-dimensional Bernstein–Doetsch argument applies to the real diagonal
of a positive kernel depending only on the sum of two times.
-/

public section

open Filter Set
open scoped Topology

namespace EuclideanSemigroup

variable {f : ℝ → ℝ}
  (mid : ∀ s t : ℝ, 0 < s → 0 < t → f ((s+t)/2) ≤ (f s + f t)/2)

include mid

/-- Move a local upper bound at `a` to any point strictly above `a/2`. -/
private theorem move_bound {a x M : ℝ} (ha : 0 < a) (hx : a/2 < x)
    (hM : ∀ᶠ t in 𝓝 a, f t ≤ M) :
    ∃ N : ℝ, ∀ᶠ t in 𝓝 x, f t ≤ N := by
  let b := 2*x - a
  have hb : 0 < b := by unfold b; linarith
  have ht : Tendsto (fun t : ℝ => 2*t - b) (𝓝 x) (𝓝 a) := by
    have e : 2*x - b = a := by unfold b; ring
    exact e ▸ ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_id |>.sub
      (tendsto_const_nhds (x := b)))
  refine ⟨(M + f b)/2, ?_⟩
  filter_upwards [ht.eventually hM, ht.eventually (lt_mem_nhds ha)] with t h ht'
  have h' := mid (2*t-b) b ht' hb
  rw [show (2*t-b+b)/2 = t by ring] at h'
  exact h'.trans (by gcongr)

private theorem positive_bound {a M : ℝ} (ha : 0 < a)
    (hM : ∀ᶠ t in 𝓝 a, f t ≤ M) {x : ℝ} (hx : 0 < x) :
    ∃ N : ℝ, ∀ᶠ t in 𝓝 x, f t ≤ N := by
  have h (n : ℕ) : ∃ N : ℝ, ∀ᶠ t in 𝓝 ((3/4 : ℝ)^n * a), f t ≤ N := by
    induction n with
    | zero => simpa using (show ∃ N : ℝ, ∀ᶠ t in 𝓝 a, f t ≤ N from ⟨M,hM⟩)
    | succ n ih =>
      obtain ⟨N,hN⟩ := ih
      apply move_bound mid (by positivity) _ hN
      rw [pow_succ', mul_assoc]
      have hp : 0 < (3/4 : ℝ)^n * a := by positivity
      linarith
  have ht : Tendsto (fun n : ℕ => (3/4 : ℝ)^n * a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4 : ℝ))
      (by norm_num) (by norm_num)).mul_const a
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hx)).exists
  obtain ⟨N,hN⟩ := h n
  exact move_bound mid (by positivity) (by linarith) hN

/-- On a positive length interval, midpoint convexity and a single upper
bound suffice for continuity on the entire positive ray. -/
theorem continuousOn_Ioi_of_midpoint_bound
    (bounded : ∃ a b M : ℝ, 0 < a ∧ a < b ∧ ∀ t ∈ Ioo a b, f t ≤ M) :
    ContinuousOn f (Ioi 0) := by
  obtain ⟨a,b,M,ha,hab,hM⟩ := bounded
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hc : ∀ᶠ t in 𝓝 c, f t ≤ M := by
    filter_upwards [Ioo_mem_nhds hac hcb] with t ht
    exact hM t ht
  apply continuousOn_of_forall_continuousAt
  intro x hx
  change 0 < x at hx
  obtain ⟨N,hN⟩ := positive_bound mid (ha.trans hac) hc hx
  have hu (n : ℕ) : ∀ᶠ t in 𝓝 x, f t ≤ f x + (1/2 : ℝ)^n * (N - f x) := by
    induction n with
    | zero => simpa using hN
    | succ n ih =>
      have ht : Tendsto (fun t : ℝ => 2*t-x) (𝓝 x) (𝓝 x) := by
        simpa only [two_mul, add_sub_cancel_right, id_eq] using
          ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 x) (𝓝 x)).const_mul 2).sub_const x
      filter_upwards [ht.eventually ih, ht.eventually (lt_mem_nhds hx)] with t h ht'
      have h' := mid (2*t-x) x ht' hx
      rw [show (2*t-x+x)/2 = t by ring] at h'
      rw [pow_succ]
      linarith
  have upper (y : ℝ) (hy : f x < y) : ∀ᶠ t in 𝓝 x, f t < y := by
    have ht : Tendsto (fun n : ℕ => f x + (1/2 : ℝ)^n * (N - f x)) atTop (𝓝 (f x)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (N - f x)).const_add (f x)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hy)).exists
    exact (hu n).mono fun _ h => h.trans_lt hn
  refine tendsto_order.mpr ⟨?_, upper⟩
  intro y hy
  have ht : Tendsto (fun t : ℝ => 2*x-t) (𝓝 x) (𝓝 x) := by
    simpa only [two_mul, add_sub_cancel_right, id_eq] using
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 x) (𝓝 x)).const_sub (2*x)
  filter_upwards [ht.eventually (upper (2*f x-y) (by linarith)), ht.eventually (lt_mem_nhds hx),
    lt_mem_nhds hx] with t h ht' ht''
  have h' := mid (2*x-t) t ht' ht''
  rw [show (2*x-t+t)/2 = x by ring] at h'
  linarith

end EuclideanSemigroup

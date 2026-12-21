module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Integrating in the time direction of an open cylinder

Rescaling the oriented interval to the unit interval treats both signs
of the time coordinate and also gives smoothness at time zero.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Set MeasureTheory
open scoped ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeIntegral (a : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ∫ s in (0 : ℝ)..p.1, a (s, p.2)

variable {U : Set E} {b : ℝ} {a : ℝ × E → ℝ}
  (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a (Ioo (-b) b ×ˢ U))

private theorem interval_subset_strip {t : ℝ} (ht : t ∈ Ioo (-b) b) :
    [[(0 : ℝ), t]] ⊆ Ioo (-b) b := by
  have hb : 0 < b := (abs_nonneg t).trans_lt (abs_lt.mpr ht)
  intro s hs
  exact ⟨(lt_min (neg_lt_zero.mpr hb) ht.1).trans_le hs.1,
    hs.2.trans_lt (max_lt hb ht.2)⟩

include hU ha

theorem contDiffOn_timeIntegral : ContDiffOn ℝ ∞ (timeIntegral a) (Ioo (-b) b ×ˢ U) := by
  let F (p : ℝ × E) (s : ℝ) := a (p.1 * s, p.2)
  have hF : ContDiffOn ℝ ∞ F.uncurry ((Ioo (-b) b ×ˢ U) ×ˢ [[(0 : ℝ), 1]]) := by
    apply ha.comp (f := fun q : (ℝ × E) × ℝ => (q.1.1 * q.2, q.1.2)) (by fun_prop)
    rintro ⟨⟨t, x⟩, s⟩ ⟨⟨ht, hx⟩, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨abs_lt.mp ?_, hx⟩
    change |t * s| < b
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg t) hs.2).trans_lt (abs_lt.mpr ht)
  have h := ContDiffOn.parametric_intervalIntegral (μ := volume) (f := F) (n := ⊤)
    (isOpen_Ioo.prod hU) hF
  apply (contDiffOn_fst.smul h).congr
  intro p _
  change timeIntegral a p = p.1 • ∫ s in (0 : ℝ)..1, F p s
  simpa only [timeIntegral, F, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => a (s, p.2)) p.1).symm

theorem hasFDerivAt_timeIntegral_space {t : ℝ} {x : E} (hp : (t, x) ∈ Ioo (-b) b ×ˢ U) :
    HasFDerivAt (fun y => timeIntegral a (t, y))
      (∫ s in (0 : ℝ)..t, (fderiv ℝ a (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hI := interval_subset_strip hp.1
  let F (y : E) (s : ℝ) := a (s, y)
  have hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ [[(0 : ℝ), t]]) :=
    (ha.of_le (by simp)).comp (f := fun p : E × ℝ => (p.2, p.1))
      (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ h => ⟨hI h.2, h.1⟩)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := F) (hU.mem_nhds hp.2) hF
  have he : (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y => F y s) x) =
      ∫ s in (0 : ℝ)..t, (fderiv ℝ a (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hx : (s, x) ∈ Ioo (-b) b ×ˢ U := ⟨hI hs, hp.2⟩
    have hh := (ha.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds hx)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  rw [← he]
  exact hd

end Wormholes.Spatial.Germ.Cylinder

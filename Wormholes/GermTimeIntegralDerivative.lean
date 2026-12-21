module

public import Wormholes.GermTimeIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full derivative of a time integral

The time component is an endpoint term. The other component is the integral
of the spatial differential along the oriented time interval.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Set MeasureTheory
open scoped ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {b : ℝ} {a : ℝ × E → ℝ}
  (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a (Ioo (-b) b ×ˢ U))
  {t : ℝ} {x : E} (hp : (t, x) ∈ Ioo (-b) b ×ˢ U)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hp in
private theorem timeSegment_mapsTo :
    MapsTo (fun s => (s, x)) [[(0 : ℝ), t]] (Ioo (-b) b ×ˢ U) := by
  have hb : 0 < b := (abs_nonneg t).trans_lt (abs_lt.mpr hp.1)
  have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
  exact fun _ hs => ⟨OrdConnected.uIcc_subset inferInstance h0 hp.1 hs, hp.2⟩

include hU ha hp

theorem hasDerivAt_timeIntegral :
    HasDerivAt (fun s => timeIntegral a (s, x)) (a (t, x)) t := by
  have hc : ContinuousOn (fun s => a (s, x)) (Ioo (-b) b) :=
    ha.continuousOn.comp (f := fun s => (s, x)) (by fun_prop) (fun _ hs => ⟨hs, hp.2⟩)
  have hi : IntervalIntegrable (fun s => a (s, x)) volume 0 t :=
    (ha.continuousOn.comp (f := fun s => (s, x)) (by fun_prop)
      (timeSegment_mapsTo hp)).intervalIntegrable
  have ht : ContinuousAt (fun s => a (s, x)) t :=
    (ha.continuousOn.continuousAt ((isOpen_Ioo.prod hU).mem_nhds hp)).comp
      (f := fun s => (s, x)) (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t hp.1) ht

theorem fderiv_timeIntegral_apply (r : ℝ) (v : E) :
    fderiv ℝ (timeIntegral a) (t, x) (r, v) =
      r * a (t, x) + ∫ s in (0 : ℝ)..t, fderiv ℝ a (s, x) (0, v) := by
  have hd := ((contDiffOn_timeIntegral hU ha).contDiffAt
    ((isOpen_Ioo.prod hU).mem_nhds hp)).differentiableAt (by simp)
  have ht := (hd.hasFDerivAt.comp (f := fun s => (s, x)) t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).unique
    (hasDerivAt_timeIntegral hU ha hp).hasFDerivAt
  have hx := (hd.hasFDerivAt.comp (f := fun y => (t, y)) x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).unique
    (hasFDerivAt_timeIntegral_space hU ha hp)
  have hi : IntervalIntegrable
      (fun s => (fderiv ℝ a (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) volume 0 t := by
    have hc := ha.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod hU) (by simp)
    exact ((hc.comp (f := fun s => (s, x)) (by fun_prop)
      (timeSegment_mapsTo hp)).clm_comp continuousOn_const).intervalIntegrable
  rw [show (r, v) = (r, (0 : E)) + ((0 : ℝ), v) by simp, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun ht r)
    ((DFunLike.congr_fun hx v).trans (ContinuousLinearMap.intervalIntegral_apply hi v))

end Wormholes.Spatial.Germ.Cylinder

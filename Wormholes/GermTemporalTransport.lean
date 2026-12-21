module

public import Wormholes.GermTemporalGauge
public import Wormholes.GermTimePhase

/-!
# Changing time along a circle bundle with static curvature

Transport first to the central slice and then along the second time segment. The preservation theorem compares arbitrary
paths with the same spatial coordinate and spatial velocity, including
paths with varying time.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

open scoped ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {b : ℝ} {t : ℝ} {x : E}

local notation "Ω" => Set.prod (Ioo (-b) b) U
local notation "T" => ((1 : ℝ), (0 : E))

variable (A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ)

/-- The phase multiplying the line coordinate for transport from p to q
over the same spatial point. -/
def timePhase (p q : ℝ × E) : Circle :=
  Circle.exp (temporalPrimitive A p - temporalPrimitive A q)

theorem timePhase_self (p : ℝ × E) : timePhase A p p = 1 := by simp [timePhase]

theorem timePhase_trans (p q r : ℝ × E) :
    timePhase A q r * timePhase A p q = timePhase A p r := by
  rw [timePhase, timePhase, timePhase, ← Circle.exp_add]
  congr 1
  abel

/-- Horizontal lift equation for the local form d + i A. -/
def HorizontalAt (p : ℝ → ℝ × E) (z : ℝ → Circle) (s : ℝ) : Prop :=
  HasDerivAt (fun u => (z u : ℂ))
    (-(A (p s) (deriv p s) : ℂ) * Complex.I * (z s : ℂ)) s

variable {A} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ A (Ioo (-b) b ×ˢ U))

include hU ha

theorem temporalPrimitive_along {p : ℝ → ℝ × E} {s : ℝ} {w : ℝ × E}
    (hp : HasDerivAt p w s) (h : p s ∈ Ω) (hF : StaticCurvature A U b) :
    HasDerivAt (temporalPrimitive A ∘ p)
      (A (p s) w - A (0,(p s).2) (0,w.2)) s := by
  have hd := ((temporalPrimitive_smooth hU ha).contDiffAt
    ((isOpen_Ioo.prod hU).mem_nhds h)).differentiableAt (by simp)
  have he : A (p s) - fderiv ℝ (temporalPrimitive A) (p s) = slicePotential A (p s) :=
    temporalGauge_eq_slice hU ha hF h.1 h.2
  have he' : fderiv ℝ (temporalPrimitive A) (p s) = A (p s) - slicePotential A (p s) :=
    by rw [← he, sub_sub_cancel]
  have hg := hd.hasFDerivAt.comp_hasDerivAt s hp
  rw [he'] at hg
  exact hg

theorem timePhase_horizontal {p q : ℝ → ℝ × E} {s : ℝ} {u v : ℝ × E}
    (hp : HasDerivAt p u s) (hq : HasDerivAt q v s) (h : p s ∈ Ω) (h' : q s ∈ Ω)
    (hx : (p s).2 = (q s).2) (hv : u.2 = v.2) (hF : StaticCurvature A U b)
    {z : ℝ → Circle} (hz : HorizontalAt A p z s) :
    HorizontalAt A q (fun r => timePhase A (p r) (q r) * z r) s := by
  have hd := (temporalPrimitive_along hU ha hp h hF).sub
    (temporalPrimitive_along hU ha hq h' hF)
  rw [hx, hv, sub_sub_sub_cancel_right] at hd
  unfold HorizontalAt at hz ⊢
  rw [hp.deriv] at hz
  rw [hq.deriv]
  simp only [timePhase, Circle.coe_mul]
  convert (phase_deriv hd).mul hz using 1
  · rfl
  simp only [Function.comp_apply, Pi.sub_apply, Complex.ofReal_sub]
  ring

theorem temporal_zero_transport (ht : t ∈ Ioo (-b) b) (hx : x ∈ U) (z : Circle) :
    HorizontalAt A (fun s => (s,x)) (fun s => timePhase A (0,x) (s,x) * z) t := by
  have hd : HasDerivAt (fun s => (s,x)) T t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have ha' := (hasDerivAt_const t (temporalPrimitive A (0,x))).sub
    (temporalPrimitive_time hU ha ht hx)
  unfold HorizontalAt
  rw [hd.deriv]
  simp only [timePhase, Circle.coe_mul, ← mul_assoc]
  rw [zero_sub] at ha'
  simpa only [Pi.sub_apply, Complex.ofReal_neg] using
    (phase_deriv ha').mul_const (z : ℂ)

theorem temporal_zero_unique (hb : 0 < b) (hx : x ∈ U)
    (z : ℝ → Circle) (hz : ∀ s ∈ Ioo (-b) b, HorizontalAt A (fun r => (r,x)) z s)
    (ht : t ∈ Ioo (-b) b) : z t = timePhase A (0,x) (t,x) * z 0 := by
  refine phase_unique (v := fun s => -A (s,x) T) (g := z)
    (h := fun s => timePhase A (0,x) (s,x) * z 0) hb ?_ ?_ (by rw [timePhase_self, one_mul]) ht
  · intro s hs
    have hd : HasDerivAt (fun r => (r,x)) T s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    simpa only [HorizontalAt, hd.deriv, Complex.ofReal_neg] using hz s hs
  · intro s hs
    have hd : HasDerivAt (fun r => (r,x)) T s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    simpa only [HorizontalAt, hd.deriv, Complex.ofReal_neg] using
      temporal_zero_transport hU ha hs hx (z 0)

end Wormholes.Spatial.Germ.Cylinder

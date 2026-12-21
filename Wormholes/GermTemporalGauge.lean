module

public import Wormholes.GermTimeCurvature
public import Wormholes.GermTimeIntegralDerivative
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The canonical temporal gauge of a static circle field

The primitive integrates the connection along a time segment starting
at the central slice. Vanishing mixed curvature makes the transformed
potential exactly the pullback of its restriction.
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

/-- The time component of the real local connection coefficient. -/
def temporalPart (p : ℝ × E) : ℝ := A p T

/-- The real phase integrated from the zero slice. -/
def temporalPrimitive : ℝ × E → ℝ := timeIntegral (temporalPart A)

/-- Pullback of the potential on the central slice. -/
def slicePotential (p : ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  (A (0,p.2)).comp ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E))

theorem temporalPrimitive_zero (x : E) : temporalPrimitive A (0,x) = 0 := by
  simp [temporalPrimitive, timeIntegral]

variable {A} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ A (Ioo (-b) b ×ˢ U))

include ha in
theorem temporalPart_smooth : ContDiffOn ℝ ∞ (temporalPart A) (Ω) :=
  ha.clm_apply contDiffOn_const

include hU ha

theorem temporalPrimitive_smooth : ContDiffOn ℝ ∞ (temporalPrimitive A) (Ω) :=
  contDiffOn_timeIntegral hU (temporalPart_smooth ha)

theorem temporalPrimitive_time (ht : t ∈ Ioo (-b) b) (hx : x ∈ U) :
    HasDerivAt (fun s => temporalPrimitive A (s,x)) (A (t,x) T) t :=
  hasDerivAt_timeIntegral hU (temporalPart_smooth ha) ⟨ht,hx⟩

theorem temporalPart_deriv (ht : t ∈ Ioo (-b) b) (hx : x ∈ U) (u : ℝ × E) :
    fderiv ℝ (temporalPart A) (t,x) u = fderiv ℝ A (t,x) u T := by
  have hd := (ha.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds (x := (t,x)) ⟨ht,hx⟩)).differentiableAt
    (by simp)
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const T _)
  unfold temporalPart
  rw [h.fderiv]
  simp

theorem spatialPart_deriv (hF : StaticCurvature A U b) (ht : t ∈ Ioo (-b) b)
    (hx : x ∈ U) (v : E) :
    HasDerivAt (fun s => A (s,x) (0,v)) (fderiv ℝ (temporalPart A) (t,x) (0,v)) t := by
  have hd := (ha.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds (x := (t,x)) ⟨ht,hx⟩)).differentiableAt
    (by simp)
  have hp : HasDerivAt (fun s => (s,x)) T t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h₁ : HasDerivAt (fun s => A (s,x)) (fderiv ℝ A (t,x) T) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s,x)) t hd.hasFDerivAt hp
  have h := h₁.clm_apply (hasDerivAt_const t ((0 : ℝ),v))
  rw [map_zero, add_zero] at h
  rw [temporalPart_deriv hU ha ht hx, ← hF.mixed_eq hx ht v]
  exact h

theorem temporalPrimitive_spatial (hF : StaticCurvature A U b) (ht : t ∈ Ioo (-b) b)
    (hx : x ∈ U) (v : E) :
    (∫ s in (0 : ℝ)..t, fderiv ℝ (temporalPart A) (s,x) (0,v)) =
      A (t,x) (0,v) - A (0,x) (0,v) := by
  have hb : 0 < b := (abs_nonneg t).trans_lt (abs_lt.mpr ht)
  have h₀ : 0 ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb,hb⟩
  have hi := OrdConnected.uIcc_subset inferInstance h₀ ht
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => A (s,x) (0,v)) (fun _ hs => spatialPart_deriv hU ha hF (hi hs) hx v)
  have hc := (temporalPart_smooth ha).continuousOn_fderiv_of_isOpen
    (isOpen_Ioo.prod hU) (by simp)
  exact ((hc.comp (f := fun s => (s,x)) (by fun_prop)
    (fun s hs => ⟨hi hs,hx⟩)).clm_apply continuousOn_const).intervalIntegrable

theorem temporalGauge_eq_slice (hF : StaticCurvature A U b) (ht : t ∈ Ioo (-b) b)
    (hx : x ∈ U) :
    A (t,x) - fderiv ℝ (temporalPrimitive A) (t,x) = slicePotential A (t,x) := by
  apply ContinuousLinearMap.ext
  rintro ⟨r,v⟩
  change A (t,x) (r,v) - fderiv ℝ (timeIntegral (temporalPart A)) (t,x) (r,v) =
    A (0,x) (0,v)
  rw [fderiv_timeIntegral_apply hU (temporalPart_smooth ha) ⟨ht,hx⟩,
    temporalPrimitive_spatial hU ha hF ht hx, temporalPart]
  have he : A (t,x) (r,v) = r * A (t,x) T + A (t,x) (0,v) := by
    rw [show (r,v) = r • T + ((0 : ℝ),v) by simp, map_add, map_smul, smul_eq_mul]
  rw [he]
  abel

end Wormholes.Spatial.Germ.Cylinder

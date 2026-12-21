module

public import Wormholes.GermGaugeSymmetry
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Infinitesimal symmetry of the potential up to a vertical field

Time differentiation commutes with exterior differentiation in the
product chart. If the infinitesimal change of the potential is locally
exact, the curvature has zero time derivative. The reflection condition
is used only at time zero.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {b : ℝ} {t : ℝ} {x : E} {p : ℝ × E}

local notation "Ω" => Set.prod (Ioo (-b) b) U
local notation "T" => ((1 : ℝ), (0 : E))

structure InfinitesimalGaugeSymmetry (A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ)
    (U : Set E) (b : ℝ) : Prop where
  translation : ∀ p ∈ Ioo (-b) b ×ˢ U, ∃ φ : ℝ × E → ℝ, ContDiffAt ℝ ∞ φ p ∧
    (fun q => fderiv ℝ A q T) =ᶠ[𝓝 p] fderiv ℝ φ
  reflection : ∀ x ∈ U, LocalGaugeEq (fun q => (A (-q.1, q.2)).comp (timeFlip E)) A (0, x)

variable {A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ}

theorem fieldStrength_locally_exact {φ : ℝ × E → ℝ} (hφ : ContDiffAt ℝ ∞ φ p)
    (he : A =ᶠ[𝓝 p] fderiv ℝ φ) (u v : ℝ × E) : fieldStrength A p u v = 0 := by
  have hs := hφ.isSymmSndFDerivAt (by simp)
  rw [fieldStrength, he.fderiv_eq, hs.eq u v, sub_self]

/-- Interchange the derivative of the potential along time with the
derivative along an arbitrary fixed vector. -/
theorem fderiv_time_potential (ha : ContDiffAt ℝ ∞ A p) :
    fderiv ℝ (fun q => fderiv ℝ A q T) p = fderiv ℝ (fderiv ℝ A) p T := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) p :=
    (ha.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const T p)
  rw [he.fderiv, ContinuousLinearMap.comp_zero, zero_add]
  apply ContinuousLinearMap.ext
  intro u
  exact (ha.isSymmSndFDerivAt (by simp)).eq u T

theorem fieldStrength_time_deriv (ha : ContDiffAt ℝ ∞ A (t, x)) (u v : ℝ × E) :
    HasDerivAt (fun s => fieldStrength A (s, x) u v)
      (fieldStrength (fun q => fderiv ℝ A q T) (t, x) u v) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) (t, x) :=
    (ha.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc : HasDerivAt (fun s => (s, x)) T t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h (z w : ℝ × E) : HasDerivAt (fun s => fderiv ℝ A (s, x) z w)
      (fderiv ℝ (fderiv ℝ A) (t, x) T z w) t := by
    have he := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const z (t, x))).clm_apply
      (hasFDerivAt_const w (t, x))
    simp only [ContinuousLinearMap.comp_zero, zero_add] at he
    exact he.comp_hasDerivAt t hc
  unfold fieldStrength
  rw [fderiv_time_potential ha]
  exact (h u v).sub (h v u)

theorem InfinitesimalGaugeSymmetry.staticCurvature (h : InfinitesimalGaugeSymmetry A U b)
    (ha : ContDiffOn ℝ ∞ A (Ω)) (hU : IsOpen U) (hb : 0 < b) :
    StaticCurvature A U b := by
  have hd (p : ℝ × E) (hp : p ∈ Ω) : ContDiffAt ℝ ∞ A p :=
    ha.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds hp)
  constructor
  · intro x hx u v t ht
    have hp : (t, x) ∈ Ω := ⟨ht, hx⟩
    obtain ⟨φ, hφ, he⟩ := h.translation (t, x) hp
    have hder := fieldStrength_time_deriv (hd _ hp) u v
    rwa [fieldStrength_locally_exact hφ he u v] at hder
  · intro x hx u v
    have hp : (0, x) ∈ Ω := ⟨⟨neg_lt_zero.mpr hb, hb⟩, hx⟩
    have he := (hd _ hp).differentiableAt (by simp)
    exact (fieldStrength_timeFlip he u v).symm.trans ((h.reflection x hx).fieldStrength_eq he u v)

end Wormholes.Spatial.Germ.Cylinder

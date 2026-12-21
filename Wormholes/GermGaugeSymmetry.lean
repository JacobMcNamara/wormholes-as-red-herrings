module

public import Wormholes.GermTimeCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local symmetry up to an exact change of potential

The gauge function can be chosen separately for each point and each
translation. Pulling a potential back by a map of constant derivative
pulls its curvature back by the same map. Thus local gauge changes
cancel from both the translation and reflection identities.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {b : ℝ} {t : ℝ} {x : E} {p : ℝ × E}

local notation "Ω" => Set.prod (Ioo (-b) b) U

def timeFlip (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E) →L[ℝ] (ℝ × E) :=
  (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem timeFlip_apply (p : ℝ × E) : timeFlip E p = (-p.1, p.2) := rfl

/-- Equality up to a smooth exact differential as germs at a point. -/
def LocalGaugeEq (B A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ) (p : ℝ × E) : Prop :=
  ∃ φ : ℝ × E → ℝ, ContDiffAt ℝ ∞ φ p ∧ B =ᶠ[𝓝 p] fun q => A q - fderiv ℝ φ q

structure LocalGaugeSymmetry (A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ) (U : Set E) (b : ℝ) : Prop where
  translation : ∀ p ∈ Ioo (-b) b ×ˢ U, ∀ᶠ s : ℝ in 𝓝 0,
    LocalGaugeEq (fun q => A (q.1 + s, q.2)) A p
  reflection : ∀ x ∈ U, LocalGaugeEq (fun q => (A (-q.1, q.2)).comp (timeFlip E)) A (0, x)

variable {A B : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ}

theorem LocalGaugeEq.fieldStrength_eq (h : LocalGaugeEq B A p)
    (ha : DifferentiableAt ℝ A p) (u v : ℝ × E) :
    fieldStrength B p u v = fieldStrength A p u v := by
  obtain ⟨φ, hφ, he⟩ := h
  refine Eq.trans ?_ (fieldStrength_gauge ha hφ u v)
  unfold fieldStrength
  rw [he.fderiv_eq]

/-- The constant linear part acts on both arguments of the curvature. -/
theorem fieldStrength_pullback {f : ℝ × E → ℝ × E} {L : (ℝ × E) →L[ℝ] (ℝ × E)}
    (hf : HasFDerivAt f L p) (ha : DifferentiableAt ℝ A (f p)) (u v : ℝ × E) :
    fieldStrength (fun q => (A (f q)).comp L) p u v =
      fieldStrength A (f p) (L u) (L v) := by
  let R := (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) ℝ).flip L
  have hd : HasFDerivAt (fun q => (A (f q)).comp L)
      (R.comp ((fderiv ℝ A (f p)).comp L)) p :=
    R.hasFDerivAt.comp p (ha.hasFDerivAt.comp p hf)
  unfold fieldStrength
  rw [hd.fderiv]
  rfl

theorem fieldStrength_translate (s : ℝ) (ha : DifferentiableAt ℝ A (p.1 + s, p.2))
    (u v : ℝ × E) :
    fieldStrength (fun q => A (q.1 + s, q.2)) p u v =
      fieldStrength A (p.1 + s, p.2) u v := by
  have hf : HasFDerivAt (fun q : ℝ × E => (q.1 + s, q.2)) (ContinuousLinearMap.id ℝ _) p :=
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.add_const s).prodMk
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  exact fieldStrength_pullback hf ha u v

theorem fieldStrength_timeFlip (ha : DifferentiableAt ℝ A (0, x)) (u v : ℝ × E) :
    fieldStrength (fun q => (A (-q.1, q.2)).comp (timeFlip E)) (0, x) u v =
      fieldStrength A (0, x) (-u.1, u.2) (-v.1, v.2) := by
  have he : timeFlip E (0, x) = (0, x) := Prod.ext neg_zero rfl
  have hd : DifferentiableAt ℝ A (timeFlip E (0, x)) := he.symm ▸ ha
  have h := fieldStrength_pullback (timeFlip E).hasFDerivAt hd u v
  rw [he] at h
  exact h

theorem LocalGaugeSymmetry.locally_constant (h : LocalGaugeSymmetry A U b)
    (ha : DifferentiableOn ℝ A (Ω)) (hU : IsOpen U)
    (hx : x ∈ U) (ht : t ∈ Ioo (-b) b) (u v : ℝ × E) :
    ∀ᶠ r : ℝ in 𝓝 t, fieldStrength A (r, x) u v = fieldStrength A (t, x) u v := by
  have he : Tendsto (fun r : ℝ => r - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuousAt_id (x := t)).sub_const t
  have hd (r : ℝ) (hr : r ∈ Ioo (-b) b) : DifferentiableAt ℝ A (r, x) :=
    ha.differentiableAt ((isOpen_Ioo.prod hU).mem_nhds ⟨hr, hx⟩)
  filter_upwards [he.eventually (h.translation (t, x) ⟨ht, hx⟩),
    isOpen_Ioo.mem_nhds ht] with r hg hr
  have h₁ := hg.fieldStrength_eq (hd t ht) u v
  have h₂ : DifferentiableAt ℝ A (t + (r - t), x) := by
    rw [add_sub_cancel]
    exact hd r hr
  rw [fieldStrength_translate (p := (t, x)) (r - t) h₂] at h₁
  simpa only [add_sub_cancel] using h₁

theorem LocalGaugeSymmetry.staticCurvature (h : LocalGaugeSymmetry A U b)
    (ha : ContDiffOn ℝ ∞ A (Ω)) (hU : IsOpen U) (hb : 0 < b) :
    StaticCurvature A U b := by
  have hd := ha.differentiableOn (by simp)
  constructor
  · intro x hx u v t ht
    exact (hasDerivAt_const t (fieldStrength A (t, x) u v)).congr_of_eventuallyEq
      (h.locally_constant hd hU hx ht u v)
  · intro x hx u v
    have hp : (0, x) ∈ Ω := ⟨⟨neg_lt_zero.mpr hb, hb⟩, hx⟩
    have he := hd.differentiableAt ((isOpen_Ioo.prod hU).mem_nhds hp)
    exact (fieldStrength_timeFlip he u v).symm.trans ((h.reflection x hx).fieldStrength_eq he u v)

end Wormholes.Spatial.Germ.Cylinder

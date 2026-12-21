module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Tactic.Linarith

/-!
# Curvature in time coordinates

For a real potential A write F = dA. Assume ∂ₜF = 0 throughout the
coordinate neighborhood and invariance of F at t = 0 under reflection
of the time coordinate. We deduce F(t,x) = F(0,x) and F(∂ₜ,v) = 0.
Both assumptions concern the curvature. The potential need not be
invariant in the chosen gauge.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

open scoped ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {b : ℝ} {t : ℝ} {x : E}

local notation "T" => ((1 : ℝ), (0 : E))

variable (A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ)

/-- Exterior derivative of the real potential in linear coordinates. -/
def fieldStrength (p u v : ℝ × E) : ℝ :=
  fderiv ℝ A p u v - fderiv ℝ A p v u

/-- The time derivative of F vanishes on the strip, and F is invariant
under reflection at the central slice. -/
structure StaticCurvature (U : Set E) (b : ℝ) : Prop where
  timeDeriv_zero : ∀ x ∈ U, ∀ u v : ℝ × E, ∀ t ∈ Ioo (-b) b,
    HasDerivAt (fun s => fieldStrength A (s,x) u v) 0 t
  reflection : ∀ x ∈ U, ∀ u v : ℝ × E,
    fieldStrength A (0,x) (-u.1,u.2) (-v.1,v.2) = fieldStrength A (0,x) u v

theorem fieldStrength_temporal_neg (x v : E) :
    fieldStrength A (0,x) (-1,0) (0,v) = -fieldStrength A (0,x) T (0,v) := by
  rw [show ((-1 : ℝ), (0 : E)) = -T by simp]
  simp only [fieldStrength, map_neg, neg_apply, neg_sub, sub_neg_eq_add,
    neg_add_eq_sub]

variable {A}

theorem StaticCurvature.eq_zero_slice (h : StaticCurvature A U b) (hu : x ∈ U)
    (ht : t ∈ Ioo (-b) b) (u v : ℝ × E) :
    fieldStrength A (t,x) u v = fieldStrength A (0,x) u v := by
  have h₀ : 0 ∈ Ioo (-b) b := by
    obtain ⟨hl, hr⟩ := ht
    exact ⟨by linarith, by linarith⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h.timeDeriv_zero x hu u v s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h.timeDeriv_zero x hu u v s hs).deriv) ht h₀

theorem StaticCurvature.mixed_zero (h : StaticCurvature A U b) (hu : x ∈ U)
    (ht : t ∈ Ioo (-b) b) (v : E) : fieldStrength A (t,x) T (0,v) = 0 := by
  have he := h.reflection x hu T (0,v)
  change fieldStrength A (0,x) (-1,0) (-0,v) = fieldStrength A (0,x) T (0,v) at he
  rw [neg_zero, fieldStrength_temporal_neg] at he
  rw [h.eq_zero_slice hu ht]
  linarith

theorem StaticCurvature.mixed_eq (h : StaticCurvature A U b) (hu : x ∈ U)
    (ht : t ∈ Ioo (-b) b) (v : E) :
    fderiv ℝ A (t,x) T (0,v) = fderiv ℝ A (t,x) (0,v) T :=
  sub_eq_zero.mp (h.mixed_zero hu ht v)

theorem fieldStrength_gauge {p : ℝ × E} (ha : DifferentiableAt ℝ A p)
    {φ : ℝ × E → ℝ} (hφ : ContDiffAt ℝ ∞ φ p) (u v : ℝ × E) :
    fieldStrength (fun q => A q - fderiv ℝ φ q) p u v = fieldStrength A p u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hs := hφ.isSymmSndFDerivAt (by simp)
  have he : HasFDerivAt (fun q => A q - fderiv ℝ φ q)
      (fderiv ℝ A p - fderiv ℝ (fderiv ℝ φ) p) p := ha.hasFDerivAt.sub hd.hasFDerivAt
  simp only [fieldStrength, he.fderiv, sub_apply, hs.eq u v]
  abel

end Wormholes.Spatial.Germ.Cylinder

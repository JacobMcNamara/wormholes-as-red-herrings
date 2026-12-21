module

public import Wormholes.GermTemporalTransport

/-!
# Horizontal lifts on an overlap of two gauges

The difference of the two potentials evaluated on the coordinate
velocities determines the transition derivative. Inverting the transition
reverses that difference, so horizontality passes in both directions.
-/

public section

namespace Wormholes.Spatial.Germ.Cylinder

variable {g z : ℝ → Circle} {s : ℝ}

/-- Reversing a transition exchanges the two potential values. -/
theorem transition_deriv_inv {a b : ℝ}
    (hg : HasDerivAt (fun r => (g r : ℂ)) (↑(a - b) * Complex.I * (g s : ℂ)) s) :
    HasDerivAt (fun r => (((g r)⁻¹ : Circle) : ℂ))
      (↑(b - a) * Complex.I * (((g s)⁻¹ : Circle) : ℂ)) s := by
  simp only [Circle.coe_inv]
  convert hg.fun_inv (Circle.coe_ne_zero (g s)) using 1
  rw [eq_div_iff (pow_ne_zero 2 (Circle.coe_ne_zero _)), mul_assoc, sq,
    inv_mul_cancel_left₀ (Circle.coe_ne_zero _), Complex.ofReal_sub, Complex.ofReal_sub]
  ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ} {B : (ℝ × F) → (ℝ × F) →L[ℝ] ℝ}
  {p : ℝ → ℝ × E} {q : ℝ → ℝ × F}

theorem horizontal_mul_transition
    (hg : HasDerivAt (fun r => (g r : ℂ))
      (↑(A (p s) (deriv p s) - B (q s) (deriv q s)) * Complex.I * (g s : ℂ)) s)
    (hz : HorizontalAt A p z s) :
    HorizontalAt B q (fun r => g r * z r) s := by
  unfold HorizontalAt at hz ⊢
  simp only [Circle.coe_mul]
  convert hg.mul hz using 1
  rw [Complex.ofReal_sub]
  ring

/-- The same lifted path is horizontal in either chart. -/
theorem horizontal_change
    (hg : HasDerivAt (fun r => (g r : ℂ))
      (↑(A (p s) (deriv p s) - B (q s) (deriv q s)) * Complex.I * (g s : ℂ)) s) :
    HorizontalAt B q (fun r => g r * z r) s ↔ HorizontalAt A p z s := by
  refine ⟨fun hz => ?_, horizontal_mul_transition hg⟩
  simpa only [inv_mul_cancel_left] using
    horizontal_mul_transition (g := fun r => (g r)⁻¹) (transition_deriv_inv hg) hz

end Wormholes.Spatial.Germ.Cylinder

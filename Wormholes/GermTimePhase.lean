module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Ring

/-!
# Circle parallel transport on a time interval

For two local real primitives, the difference of their derivatives
governs the circle transition. Uniqueness follows by differentiating
the quotient of two solutions, so a logarithm of the transition is
unnecessary.
-/

public section

namespace Wormholes.Spatial.Germ.Cylinder

theorem phase_deriv {a : ℝ → ℝ} {v t : ℝ} (ha : HasDerivAt a v t) :
    HasDerivAt (fun s => (Circle.exp (a s) : ℂ))
      ((v : ℂ) * Complex.I * (Circle.exp (a t) : ℂ)) t := by
  rw [mul_comm ((v : ℂ) * Complex.I)]
  exact (ha.ofReal_comp.mul_const Complex.I).cexp

variable {b : ℝ} {v a c a' c' : ℝ → ℝ} {g h : ℝ → Circle}

/-- Circle paths with the same angular velocity and the same value at
time zero agree on the entire open interval. -/
theorem phase_unique (hb : 0 < b)
    (hg : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun s => (g s : ℂ))
      ((v t : ℂ) * Complex.I * (g t : ℂ)) t)
    (hh : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun s => (h s : ℂ))
      ((v t : ℂ) * Complex.I * (h t : ℂ)) t)
    (h0 : g 0 = h 0) {t : ℝ} (ht : t ∈ Set.Ioo (-b) b) :
    g t = h t := by
  let u : ℝ → ℂ := fun s => (g s : ℂ) / (h s : ℂ)
  have hd : ∀ s ∈ Set.Ioo (-b) b, HasDerivAt u 0 s := by
    intro s hs
    convert (hg s hs).fun_div (hh s hs) (Circle.coe_ne_zero (h s)) using 1
    ring
  have hz : (0 : ℝ) ∈ Set.Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
  have he : u t = u 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hd _ hs).deriv) ht hz
  apply Circle.ext
  apply (div_eq_one_iff_eq (Circle.coe_ne_zero (h t))).mp
  exact he.trans (by simp [u, h0])

/-- A real primitive normalized at zero yields the unique transport
from the initial point. -/
theorem phase_transport (hb : 0 < b)
    (ha : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt a (a' t) t)
    (hg : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun s => (g s : ℂ))
      ((a' t : ℂ) * Complex.I * (g t : ℂ)) t)
    (ha0 : a 0 = 0) {t : ℝ} (ht : t ∈ Set.Ioo (-b) b) :
    g t = Circle.exp (a t) * g 0 := by
  refine phase_unique (h := fun s => Circle.exp (a s) * g 0) hb hg ?_ (by simp [ha0]) ht
  intro s hs
  simp only [Circle.coe_mul, ← mul_assoc]
  exact (phase_deriv (ha s hs)).mul_const (g 0 : ℂ)

/-- Transport to the zero slice removes the time dependence from the
transition between the two gauges. -/
theorem phase_overlap (hb : 0 < b)
    (ha : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt a (a' t) t)
    (hc : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt c (c' t) t)
    (hg : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun s => (g s : ℂ))
      (↑(c' t - a' t) * Complex.I * (g t : ℂ)) t)
    (ha0 : a 0 = 0) (hc0 : c 0 = 0) {t : ℝ} (ht : t ∈ Set.Ioo (-b) b) :
    Circle.exp (a t) * g t * (Circle.exp (c t))⁻¹ = g 0 := by
  have he := phase_transport (a := fun s => c s - a s) (a' := fun s => c' s - a' s)
    hb (fun s hs => (hc s hs).sub (ha s hs)) hg (by simp [ha0, hc0]) ht
  rw [he, ← mul_assoc, ← Circle.exp_add, add_sub_cancel, mul_comm (Circle.exp (c t)),
    mul_inv_cancel_right]

end Wormholes.Spatial.Germ.Cylinder

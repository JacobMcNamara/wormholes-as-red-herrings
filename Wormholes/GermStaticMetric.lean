module

public import Wormholes.PinPlusLapse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Static splitting on a product strip

Infinitesimal time invariance gives constancy on each open time interval.
At the central slice reflection invariance forces the mixed components
of the metric to vanish. Its positive time coefficient then determines
the lapse. Spatial points and tangent coordinates have independent types.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open scoped ComplexConjugate

variable {X : Type*} {U : Set X} {b : ℝ}

/-- A time derivative of zero determines the field throughout the strip. -/
theorem static_eq_zero_time {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hb : 0 < b) (f : ℝ → Y)
    (h : ∀ t ∈ Set.Ioo (-b) b, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Ioo (-b) b) : f t = f 0 :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h s hs).deriv) ht ⟨neg_lt_zero.mpr hb, hb⟩

/-- A stationary complex scalar real on the slice is the pullback of a real field. -/
theorem static_complex_eq_real (hb : 0 < b) (f : ℝ → X → ℂ)
    (h : ∀ x ∈ U, ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun r => f r x) 0 t)
    (h₀ : ∀ x ∈ U, conj (f 0 x) = f 0 x)
    {x : X} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo (-b) b) :
    f t x = ((f 0 x).re : ℂ) :=
  (static_eq_zero_time hb (fun r => f r x) (h x hx) ht).trans
    (Complex.conj_eq_iff_re.mp (h₀ x hx)).symm

/-- In coordinates as in (3.21), assume that the time derivative of the
metric vanishes throughout the strip. At time zero the metric is symmetric,
positive definite and invariant under reflection of the time coordinate.
The splitting with lapse N_B is proved in `StaticMetric.split`. -/
structure StaticMetric (U : Set X) (b : ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  spacetimeMetric : ℝ → X → (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ
  width : 0 < b
  symmetric : ∀ x ∈ U, ∀ u v, spacetimeMetric 0 x u v = spacetimeMetric 0 x v u
  positive : ∀ x ∈ U, ∀ u, u ≠ 0 → 0 < spacetimeMetric 0 x u u
  reflection : ∀ x ∈ U, ∀ (r s : ℝ) (v w : E), spacetimeMetric 0 x (-r, v) (-s, w) = spacetimeMetric 0 x (r, v)
    (s, w)
  timeDeriv_zero : ∀ x ∈ U, ∀ u v, ∀ t ∈ Set.Ioo (-b) b, HasDerivAt (fun r => spacetimeMetric r x u v) 0 t

namespace StaticMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : StaticMetric U b E)
  {x : X} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo (-b) b)

def lapse (x : X) : ℝ := Real.sqrt (m.spacetimeMetric 0 x (1, 0) (1, 0))

def spatial (x : X) : E →L[ℝ] E →L[ℝ] ℝ :=
  (m.spacetimeMetric 0 x).bilinearComp (ContinuousLinearMap.inr ℝ ℝ E) (ContinuousLinearMap.inr ℝ ℝ E)

theorem spatial_apply (v w : E) : m.spatial x v w = m.spacetimeMetric 0 x (0, v) (0, w) := rfl

include hx

theorem time_pos : 0 < m.spacetimeMetric 0 x (1, 0) (1, 0) :=
  m.positive x hx _ (fun h => one_ne_zero (congrArg Prod.fst h))

theorem lapse_pos : 0 < m.lapse x := Real.sqrt_pos.mpr (m.time_pos hx)

theorem lapse_sq : m.lapse x ^ 2 = m.spacetimeMetric 0 x (1, 0) (1, 0) :=
  Real.sq_sqrt (m.time_pos hx).le

theorem spatial_symm (v w : E) : m.spatial x v w = m.spatial x w v :=
  m.symmetric x hx _ _

theorem spatial_pos (v : E) (hv : v ≠ 0) : 0 < m.spatial x v v :=
  m.positive x hx _ (fun h => hv (congrArg Prod.snd h))

theorem mixed_zero (v : E) : m.spacetimeMetric 0 x (1, 0) (0, v) = 0 := by
  have h := m.reflection x hx 1 0 0 v
  rw [show ((-1 : ℝ), (0 : E)) = -((1 : ℝ), (0 : E)) by simp, neg_zero,
    map_neg, neg_apply] at h
  exact neg_eq_self.mp h

include ht

theorem at_zero (u v : ℝ × E) : m.spacetimeMetric t x u v = m.spacetimeMetric 0 x u v :=
  static_eq_zero_time m.width (fun r => m.spacetimeMetric r x u v) (m.timeDeriv_zero x hx u v) ht

theorem split (r s : ℝ) (v w : E) :
    m.spacetimeMetric t x (r, v) (s, w) = m.lapse x ^ 2 * r * s + m.spatial x v w := by
  have h (a : ℝ) (y : E) : (a, y) = a • ((1 : ℝ), (0 : E)) + (0, y) := by simp
  have h' : m.spacetimeMetric 0 x (0, v) (1, 0) = 0 :=
    (m.symmetric x hx _ _).trans (m.mixed_zero hx v)
  rw [m.at_zero hx ht, m.lapse_sq hx, spatial_apply, h r v, h s w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    m.mixed_zero hx, h', smul_eq_mul, mul_zero, add_zero, zero_add]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem frame_inner (c : (ℝ × E) ≃ₗ[ℝ] V)
    (hc : ∀ u v, inner ℝ (c u) (c v) = m.spacetimeMetric t x u v) (r s : ℝ) (v w : E) :
    inner ℝ (c (r, v)) (c (s, w)) = m.lapse x ^ 2 * r * s + m.spatial x v w :=
  (hc _ _).trans (m.split hx ht r s v w)

open Submodule Wormholes.PinPlus

theorem frame_reflection (c : (ℝ × E) ≃ₗ[ℝ] V)
    (hc : ∀ u v, inner ℝ (c u) (c v) = m.spacetimeMetric t x u v) (r : ℝ) (v : E) :
    (ℝ ∙ lapseNormal c (m.lapse x))ᗮ.reflection (c (r, v)) = c (-r, v) :=
  lapse_frame_reflection_of_metric c (m.lapse x) (m.lapse_pos hx) (fun y z => m.spatial x y z)
    (m.frame_inner hx ht c hc) r v

end StaticMetric

end Wormholes.Spatial.Germ.Cylinder

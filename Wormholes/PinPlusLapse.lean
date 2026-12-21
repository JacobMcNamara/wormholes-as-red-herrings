module

public import Wormholes.PinPlusCylinderFrame
public import Wormholes.GermCylinderDerivative

/-!
# The unit normal and tangent reflection for positive lapse

The length of the time vector can vary over the slice. Dividing this
vector by its length gives the unit normal. Orthogonality to the slice
identifies the tangent action of any representative of the reflection
germ with reflection across the normal hyperplane.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open Submodule
open scoped Manifold

variable {V VectorSpace : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  (c : (ℝ × VectorSpace) ≃ₗ[ℝ] V) (N : ℝ) (hN : 0 < N)
  (hc : ‖c (1, 0)‖ = N) (hp : ∀ v, inner ℝ (c (1, 0)) (c (0, v)) = 0)

def lapseNormal : V := N⁻¹ • c (1, 0)

include hN hc in
theorem lapseNormal_unit : ‖lapseNormal c N‖ = 1 := by
  rw [lapseNormal, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, hc,
    inv_mul_cancel₀ hN.ne']

include hp in
theorem lapseNormal_orthogonal (v : VectorSpace) : inner ℝ (lapseNormal c N) (c (0, v)) = 0 := by
  rw [lapseNormal, real_inner_smul_left, hp, mul_zero]

include hN hc hp in
theorem lapse_frame_reflection (t : ℝ) (v : VectorSpace) :
    (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (t, v)) = c (-t, v) := by
  have hd (r : ℝ) : c (r, v) = (r * N) • lapseNormal c N + c (0, v) := by
    rw [mul_smul, lapseNormal, smul_inv_smul₀ hN.ne', ← map_smul, ← map_add]
    simp
  have hs : (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (0, v)) = c (0, v) := by
    rw [hyperplane_apply _ (lapseNormal_unit c N hN hc), lapseNormal_orthogonal c N hp,
      mul_zero, zero_smul, sub_zero]
  rw [hd t, hd (-t), map_add, map_smul, hs,
    reflection_orthogonalComplement_singleton_eq_neg, smul_neg, neg_mul, neg_smul]

include hN hc in
theorem lapse_frame_reflection_iff :
    (∀ t : ℝ, ∀ v : VectorSpace, (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (t, v)) = c (-t, v)) ↔
      ∀ v, inner ℝ (c (1, 0)) (c (0, v)) = 0 := by
  refine ⟨?_, lapse_frame_reflection c N hN hc⟩
  intro h v
  have he : inner ℝ (lapseNormal c N) (c (0, v)) = 0 := by
    apply mem_orthogonal_singleton_iff_inner_right.mp
    apply (reflection_eq_self_iff _).mp
    simpa only [neg_zero] using h 0 v
  rw [lapseNormal, real_inner_smul_left] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hN.ne')

variable (g : VectorSpace → VectorSpace → ℝ)
  (hmetric : ∀ t s v w, inner ℝ (c (t, v)) (c (s, w)) = N ^ 2 * t * s + g v w)

include hmetric in
theorem lapse_metric_zero (w : VectorSpace) : g 0 w = 0 := by
  have h := hmetric 0 0 0 w
  rw [show ((0 : ℝ), (0 : VectorSpace)) = (0 : ℝ × VectorSpace) from rfl,
    map_zero, inner_zero_left, mul_zero, zero_add] at h
  exact h.symm

include hN hmetric in
theorem lapse_metric_time : ‖c (1, 0)‖ = N := by
  apply (sq_eq_sq₀ (norm_nonneg _) hN.le).mp
  rw [← real_inner_self_eq_norm_sq, hmetric, lapse_metric_zero c N g hmetric,
    mul_one, mul_one, add_zero]

include hmetric in
theorem lapse_metric_cross (v : VectorSpace) : inner ℝ (c (1, 0)) (c (0, v)) = 0 := by
  rw [hmetric, lapse_metric_zero c N g hmetric, mul_zero, add_zero]

include hN hmetric in
theorem lapseNormal_unit_of_metric : ‖lapseNormal c N‖ = 1 :=
  lapseNormal_unit c N hN (lapse_metric_time c N hN g hmetric)

include hN hmetric in
theorem lapse_frame_reflection_of_metric (t : ℝ) (v : VectorSpace) :
    (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (t, v)) = c (-t, v) :=
  lapse_frame_reflection c N hN (lapse_metric_time c N hN g hmetric)
    (lapse_metric_cross c N g hmetric) t v

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {ModelSpace : Type*} [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace
  ModelSpace)
  (M : Type*) [TopologicalSpace M] [ChartedSpace ModelSpace M]
  (f : Map (zero M) (zero M)) (hf : Arrow.mk f = Arrow.mk (reflection M))
  (p : ℝ × M) (hp₀ : p ∈ zero M)

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel

include hN hc hp hf hp₀ in
theorem lapse_germ_deriv (t : ℝ) (v : VectorSpace) :
    (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (t, v)) = c (mfderiv productModel productModel f.partialHomeomorph p (t, v)) := by
  rw [reflection_germ_mfderiv_model smoothModel M f hf p hp₀]
  exact lapse_frame_reflection c N hN hc hp t v

include hN hmetric hf hp₀ in
theorem lapse_germ_deriv_of_metric (t : ℝ) (v : VectorSpace) :
    (ℝ ∙ lapseNormal c N)ᗮ.reflection (c (t, v)) = c (mfderiv productModel productModel f.partialHomeomorph p (t, v)) :=
  lapse_germ_deriv c N hN (lapse_metric_time c N hN g hmetric)
    (lapse_metric_cross c N g hmetric) smoothModel M f hf p hp₀ t v

include hf in
/-- The frame, lapse and spatial metric can all depend on the point. -/
theorem lapse_germ_deriv_family (C : M → (ℝ × VectorSpace) ≃ₗ[ℝ] V)
    (N : M → ℝ) (hN : ∀ x, 0 < N x) (g : M → VectorSpace → VectorSpace → ℝ)
    (hmetric : ∀ x t s v w, inner ℝ (C x (t, v)) (C x (s, w)) = N x ^ 2 * t * s + g x v w)
    (x : M) :
    ‖lapseNormal (C x) (N x)‖ = 1 ∧
      ∀ u : V, (ℝ ∙ lapseNormal (C x) (N x))ᗮ.reflection u =
        C x (mfderiv productModel productModel f.partialHomeomorph (0, x) ((C x).symm u)) := by
  refine ⟨lapseNormal_unit_of_metric (C x) (N x) (hN x) (g x) (hmetric x), ?_⟩
  intro u
  obtain ⟨⟨t, v⟩, rfl⟩ := (C x).surjective u
  rw [LinearEquiv.symm_apply_apply]
  exact lapse_germ_deriv_of_metric (C x) (N x) (hN x) (g x) (hmetric x)
    smoothModel M f hf (0, x) rfl t v

end Wormholes.PinPlus

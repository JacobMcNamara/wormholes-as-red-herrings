module

public import Wormholes.PinCTimeAtlas
public import Wormholes.GermStaticMetric

/-!
# A time-dependent orthonormal coframe in static coordinates

At each point the two coframes at time t and at time zero measure
the same inner products. Their ratio is orthogonal. Its continuity
follows by testing a fixed vector against a time-dependent frame, using only
pointwise continuity of the given coframes.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Wormholes.Spatial.Germ.Cylinder
open Set Filter
open scoped Topology

variable {M VectorSpace V : Type*} [TopologicalSpace M] [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {b : ℝ} {U : Set M}

/-- The ratio of two continuous families of frames is continuous if
the ratio is orthogonal at each point. -/
theorem continuous_frame_ratio {X A : Type*} [TopologicalSpace X]
    (q : X → V ≃ₗᵢ[ℝ] V) (F targetFrame : X → A → V)
    (hF : ∀ a, Continuous (fun x => F x a)) (hG : ∀ a, Continuous (fun x => targetFrame x a))
    (hs : ∀ x, Function.Surjective (F x)) (he : ∀ x a, q x (F x a) = targetFrame x a) :
    Continuous q := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun x => q x v)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨u, rfl⟩ := hs x v
  have h₁ := tendsto_iff_dist_tendsto_zero.mp ((hF u).tendsto x)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((hG u).tendsto x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa only [add_zero] using h₁.add h₂)
  intro y
  change dist (q y (F x u)) (q x (F x u)) ≤ dist (F y u) (F x u) + dist (targetFrame y u) (targetFrame x u)
  calc
    _ ≤ dist (q y (F x u)) (q y (F y u)) + dist (q y (F y u)) (q x (F x u)) :=
      dist_triangle _ _ _
    _ = _ := by rw [LinearIsometryEquiv.dist_map, he, he, dist_comm (F x u)]

/-- Re-express a time-dependent orthonormal coframe in the central
time gauge. Only the values on the coordinate strip are prescribed. -/
theorem strip_metric (m : StaticMetric U b VectorSpace) (F : Times b × M → (ℝ × VectorSpace) ≃L[ℝ] V)
    (hc : ∀ u, ContinuousOn (fun p => F p u) (Prod.snd ⁻¹' U))
    (hi : ∀ p : Times b × M, p.2 ∈ U → ∀ u v,
      inner ℝ (F p u) (F p v) = m.spacetimeMetric p.1.val p.2 u v) :
    ∃ q : Times b × M → (V ≃ₗᵢ[ℝ] V), ContinuousOn q (Prod.snd ⁻¹' U) ∧
      (∀ x ∈ U, q (zeroTime m.width,x) = 1) ∧
      (∀ p : Times b × M, p.2 ∈ U → ∀ u, q p (F p u) = F (zeroTime m.width,p.2) u) := by
  classical
  let z : Times b × M → Times b × M := fun p => (zeroTime m.width, p.2)
  have hz : Continuous z := continuous_const.prodMk continuous_snd
  have hm (p : Times b × M) (hp : p.2 ∈ U) (u : ℝ × VectorSpace) :
      ‖F (z p) u‖ = ‖F p u‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (F p u),
      hi (z p) hp, hi p hp, m.at_zero hp p.1.property]
    rfl
  let ratio (p : Times b × M) (hp : p.2 ∈ U) : V ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := (F p).symm.toLinearEquiv.trans (F (z p)).toLinearEquiv
      norm_map' := by
        intro v
        change ‖F (z p) ((F p).symm v)‖ = ‖v‖
        rw [hm p hp, ContinuousLinearEquiv.apply_symm_apply] }
  let q (p : Times b × M) : V ≃ₗᵢ[ℝ] V := if hp : p.2 ∈ U then ratio p hp else 1
  have he (p : Times b × M) (hp : p.2 ∈ U) (u : ℝ × VectorSpace) : q p (F p u) = F (z p) u := by
    rw [show q p = ratio p hp from dite_eq_left hp]
    change F (z p) ((F p).symm (F p u)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨q, ?_, ?_, he⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    refine continuous_frame_ratio _ (fun p u => F p.val u) (fun p u => F (z p.val) u)
      (fun u => (hc u).domRestrict) ?_ (fun p => (F p.val).surjective) (fun p => he _ p.property)
    intro u
    exact ((hc u).comp hz.continuousOn (show MapsTo z (Prod.snd ⁻¹' U) (Prod.snd ⁻¹' U)
      from fun _ hp => hp)).domRestrict
  · intro x hx
    apply LinearIsometryEquiv.ext
    intro v
    obtain ⟨u, rfl⟩ := (F (zeroTime m.width,x)).surjective v
    exact he _ hx u

end Wormholes.PinPlus.PinC

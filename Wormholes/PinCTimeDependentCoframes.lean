module

public import Wormholes.PinCTimeAtlas
public import Wormholes.GermStaticMetric

/-!
# A coupled atlas with arbitrary time-dependent orthonormal coframes

Coordinates have a time component and a spatial chart. The orthogonal
projection of a coupled transition carries the first coframe to the
second applied to the differential of the coordinate change. Neither
the coframes nor the transitions need be fixed in time.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

structure TimeDependentCoframes (V VectorSpace : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] [FiniteDimensional ℝ V] [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
    (cover : ChartIndex → Set M) (b : ℝ) where
  width : 0 < b
  chart : ChartIndex → OpenPartialHomeomorph M VectorSpace
  source : ∀ i, (chart i).source = cover i
  atlas : Cocycle (tubeSets cover b) (pinC V)
  cont : ∀ i j, ContinuousOn (atlas.transition i j) (tubeSets cover b i ∩ tubeSets cover b j)
  metric : ∀ i, StaticMetric (cover i) b VectorSpace
  coframeAt : ChartIndex → Times b × M → (ℝ × VectorSpace) ≃L[ℝ] V
  coframe : ∀ i u, ContinuousOn (fun p => coframeAt i p u) (tubeSets cover b i)
  isometry : ∀ i (p : Times b × M), p.2 ∈ cover i → ∀ u v,
    inner ℝ (coframeAt i p u) (coframeAt i p v) = (metric i).spacetimeMetric p.1.val p.2 u v
  spatial_change : ∀ i j x, x ∈ cover i ∩ cover j →
    DifferentiableAt ℝ (chart j ∘ (chart i).symm) (chart i x)
  frame_change : ∀ i j (p : Times b × M), p.2 ∈ cover i ∩ cover j → ∀ r v,
    frame V (atlas.transition i j p) (coframeAt i p (r,v)) =
      coframeAt j p (r, fderiv ℝ (chart j ∘ (chart i).symm) (chart i p.2) v)
  connectionForm : ChartIndex → ℝ × VectorSpace → (ℝ × VectorSpace) →L[ℝ] ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (connectionForm i) (Ioo (-b) b ×ˢ (chart i).target)
  overlap : ∀ i j (p : ℝ → Times b × M) (s : ℝ) (u v : ℝ × VectorSpace),
    (p s).2 ∈ cover i ∩ cover j → ContinuousAt p s →
    HasDerivAt (inChart (chart i) ∘ p) u s →
    HasDerivAt (inChart (chart j) ∘ p) v s →
    HasDerivAt (fun r => (determinantCharacter V (atlas.transition i j (p r)) : ℂ))
      (↑(connectionForm i (inChart (chart i) (p s)) u - connectionForm j (inChart (chart j) (p s)) v) *
        Complex.I * (determinantCharacter V (atlas.transition i j (p s)) : ℂ)) s


namespace TimeDependentCoframes

variable (coframes : TimeDependentCoframes V VectorSpace cover b)

include coframes in
theorem isOpen (i : ChartIndex) : IsOpen (cover i) := (coframes.source i) ▸ (coframes.chart i).open_source

theorem change_derivative (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) (t : ℝ) :
    HasFDerivAt (fun p : ℝ × VectorSpace => (p.1, coframes.chart j ((coframes.chart i).symm p.2)))
      ((ContinuousLinearMap.fst ℝ ℝ VectorSpace).prod
        ((fderiv ℝ (coframes.chart j ∘ (coframes.chart i).symm) (coframes.chart i x)).comp
          (ContinuousLinearMap.snd ℝ ℝ VectorSpace))) (t,coframes.chart i x) := by
  exact (hasFDerivAt_fst).prodMk
    ((coframes.spatial_change i j x hx).hasFDerivAt.comp (t,coframes.chart i x) (f := Prod.snd) hasFDerivAt_snd)

theorem time_change (i j : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i ∩ cover j) :
    frame V (coframes.atlas.transition i j p) (coframes.coframeAt i p (1,0)) = coframes.coframeAt j p (1,0) := by
  rw [coframes.frame_change i j p hx, map_zero]

theorem lapse_norm (i : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i) :
    ‖coframes.coframeAt i p (1,0)‖ = (coframes.metric i).lapse p.2 := by
  rw [StaticMetric.lapse, ← (coframes.metric i).at_zero hx p.1.property,
    ← coframes.isometry i p hx, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem lapse_change (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (coframes.metric i).lapse x = (coframes.metric j).lapse x := by
  let p := (zeroTime coframes.width,x)
  rw [← coframes.lapse_norm i p hx.1, ← coframes.lapse_norm j p hx.2, ← coframes.time_change i j p hx,
    LinearIsometryEquiv.norm_map]

end TimeDependentCoframes

end Wormholes.PinPlus.PinC

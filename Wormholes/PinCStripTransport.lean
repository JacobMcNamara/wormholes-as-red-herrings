module

public import Wormholes.PinCStripMap

/-!
# Compatibility of normalized parallel transport with chart changes

Between two charts the normalizations convert the time-dependent transition function to
its value at zero. The frame projection uses the same spatial derivative
at each time. The line projection is fixed by the transformation of
the connection along the time axis. The covering then fixes the lift.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)

local notation "z₀" => zeroTime coframes.width
local notation "z₁" => zeroTime coframes'.width
local notation "stripMap" => stripBase h f
local notation "g" => d.atlas.change


theorem frame_intertwine (i : ChartIndex) (j : J') (x : M) (hx : x ∈ cover i) (hy : f x ∈ U' j)
    (t : Times b) :
    frame V (coframes'.toSlice j (stripMap (t,x))) * frame V (g i j (t,x)) =
      frame V (g i j (z₀,x)) * frame V (coframes.toSlice i (t,x)) := by
  apply LinearIsometryEquiv.ext
  intro w
  obtain ⟨⟨r,u⟩,rfl⟩ := (coframes.coframeAt i (t,x)).surjective w
  rw [comp_frame, comp_frame, d.tangent i j (t,x) hx hy,
    coframes'.toSlice_frame j (stripMap (t,x)) hy, coframes.toSlice_frame i (t,x) hx, d.tangent i j (z₀,x) hx hy]
  rfl

theorem vertical (i : ChartIndex) (j : J') (x : M) (hx : x ∈ cover i) (hy : f x ∈ U' j)
    (s : ℝ) (hs : s ∈ Ioo (-b) b) :
    HasDerivAt (fun r => (determinantCharacter V (g i j (realTime coframes.width r,x)) : ℂ))
      (↑(temporalPart (coframes.connectionForm i) (s,coframes.chart i x) - temporalPart
        (coframes'.connectionForm j) (s,coframes'.chart j (f x))) *
        Complex.I * (determinantCharacter V (g i j (realTime coframes.width s,x)) : ℂ)) s := by
  let p (r : ℝ) := (realTime coframes.width r,x)
  have ht := realTime_deriv coframes.width hs
  have hc : ContinuousAt (realTime coframes.width) s := tendsto_subtype_rng.mpr ht.continuousAt
  have hu : HasDerivAt (inChart (coframes.chart i) ∘ p) (1,0) s :=
    ht.prodMk (hasDerivAt_const s (coframes.chart i x))
  have hv : HasDerivAt (inChart (coframes'.chart j) ∘ stripMap ∘ p) (1,0) s :=
    ht.prodMk (hasDerivAt_const s (coframes'.chart j (f x)))
  have he : inChart (coframes.chart i) (p s) = (s,coframes.chart i x) := by
    simp only [inChart, p, realTime, dite_eq_left hs]
  have he' : inChart (coframes'.chart j) (stripMap (p s)) = (s,coframes'.chart j (f x)) := by
    simp only [inChart, stripBase, p, widen_val, realTime, dite_eq_left hs]
  have h₀ := d.connection i j p s _ _ hx hy (hc.prodMk_nhds continuousAt_const) hu hv
  rw [he, he'] at h₀
  exact h₀

theorem line_intertwine (i : ChartIndex) (j : J') (x : M) (hx : x ∈ cover i) (hy : f x ∈ U' j)
    (t : Times b) :
    determinantCharacter V (coframes'.toSlice j (stripMap (t,x))) * determinantCharacter V (g i j (t,x)) =
      determinantCharacter V (g i j (z₀,x)) * determinantCharacter V (coframes.toSlice i (t,x)) := by
  rw [toSlice_line, toSlice_line]
  exact mul_inv_eq_iff_eq_mul.mp (mixed_line coframes coframes' h i j x (f x) hx hy
    (fun r => g i j (r,x)) (d.vertical i j x hx hy) t)

theorem transport (i : ChartIndex) (j : J') (p : Times b × M)
    (hx : p.2 ∈ cover i) (hy : f p.2 ∈ U' j) :
    coframes'.toSlice j (stripMap p) * g i j p = d.atZero.change i j p.2 * coframes.toSlice i p := by
  obtain ⟨t,x⟩ := p
  have : PreconnectedSpace (Times b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hc : Continuous (fun r : Times b => (r,x)) := continuous_id.prodMk continuous_const
  have hg : Continuous (fun r : Times b => g i j (r,x)) :=
    (d.local_cont i j).comp_continuous hc (fun _ => ⟨hx,hy⟩)
  have h₁ : Continuous (fun r : Times b => coframes'.toSlice j (stripMap (r,x))) :=
    (coframes'.toSlice_continuous j).comp_continuous ((continuous_stripBase h d.cont).comp hc)
      (fun _ => hy)
  have h₂ : Continuous (fun r : Times b => coframes.toSlice i (r,x)) :=
    (coframes.toSlice_continuous i).comp_continuous hc (fun _ => hx)
  refine congrFun (project_covering.eq_of_comp_eq (h₁.mul hg)
    (continuous_const.mul h₂) ?_ (z₀) ?_) t
  · funext s
    simp only [Function.comp_apply, Pi.mul_apply, map_mul]
    exact Prod.ext (d.frame_intertwine i j x hx hy s) (d.line_intertwine i j x hx hy s)
  · change coframes'.toSlice j (z₁,f x) * g i j (z₀,x) =
      g i j (z₀,x) * coframes.toSlice i (z₀,x)
    rw [toSlice_start _ _ hy, toSlice_start _ _ hx, one_mul, mul_one]

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

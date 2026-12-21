module

public import Wormholes.PinPlusAtlasMap
public import Wormholes.PinPlusMixedLine
public import Wormholes.PinCCoframeProduct

/-!
# Time-preserving changes between coupled collar charts

The map may include a shorter strip into a larger one. Different covers
and spatial coordinates are allowed. The hypotheses specify the ordinary
differential on frames and connection transformation law in every
direction, without making a choice of gauge on either side.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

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

def stripBase (h : b ≤ b') (f : M → M') (p : Times b × M) : Times b' × M' :=
  (widen h p.1,f p.2)

theorem continuous_stripBase (h : b ≤ b') (hf : Continuous f) :
    Continuous (stripBase h f) :=
  ((continuous_widen h).comp continuous_fst).prodMk (hf.comp continuous_snd)

structure StripMap (coframes : TimeDependentCoframes V VectorSpace cover b) (coframes' :
    TimeDependentCoframes V E' U' b')
    (h : b ≤ b') (f : M → M') where
  cont : Continuous f
  atlas : Cocycle.AtlasMap coframes.atlas coframes'.atlas (stripBase h f)
  local_cont : ∀ i j, ContinuousOn (atlas.change i j)
    (tubeSets cover b i ∩ stripBase h f ⁻¹' tubeSets U' b' j)
  spatial : ∀ i j x, x ∈ cover i → f x ∈ U' j →
    DifferentiableAt ℝ (coframes'.chart j ∘ f ∘ (coframes.chart i).symm) (coframes.chart i x)
  tangent : ∀ i j (p : Times b × M), p.2 ∈ cover i → f p.2 ∈ U' j → ∀ r v,
    frame V (atlas.change i j p) (coframes.coframeAt i p (r,v)) =
      coframes'.coframeAt j (stripBase h f p)
        (r, fderiv ℝ (coframes'.chart j ∘ f ∘ (coframes.chart i).symm) (coframes.chart i p.2) v)
  connection : ∀ i j (p : ℝ → Times b × M) (s : ℝ) (u : ℝ × VectorSpace) (v : ℝ × E'),
    (p s).2 ∈ cover i → f (p s).2 ∈ U' j → ContinuousAt p s →
    HasDerivAt (inChart (coframes.chart i) ∘ p) u s →
    HasDerivAt (inChart (coframes'.chart j) ∘ stripBase h f ∘ p) v s →
    HasDerivAt (fun r => (determinantCharacter V (atlas.change i j (p r)) : ℂ))
      (↑(coframes.connectionForm i (inChart (coframes.chart i) (p s)) u -
          coframes'.connectionForm j (inChart (coframes'.chart j) (stripBase h f (p s))) v) *
        Complex.I * (determinantCharacter V (atlas.change i j (p s)) : ℂ)) s

namespace StripMap

variable (d : StripMap coframes coframes' h f)

local notation "z₀" => zeroTime coframes.width
local notation "stripMap" => stripBase h f
local notation "g" => d.atlas.change

theorem timeVector (i : ChartIndex) (j : J') (p : Times b × M) (hx : p.2 ∈ cover i) (hy : f p.2 ∈ U' j) :
    frame V (g i j p) (coframes.coframeAt i p (1,0)) = coframes'.coframeAt j (stripMap p) (1,0) := by
  rw [d.tangent i j p hx hy, map_zero]

include d in
theorem lapse (i : ChartIndex) (j : J') (x : M) (hx : x ∈ cover i) (hy : f x ∈ U' j) :
    (coframes.metric i).lapse x = (coframes'.metric j).lapse (f x) := by
  let p := (z₀,x)
  refine (coframes.lapse_norm i p hx).symm.trans (Eq.trans ?_ (coframes'.lapse_norm j (stripMap p) hy))
  rw [
    ← d.timeVector i j p hx hy, LinearIsometryEquiv.norm_map]

def atZero : Cocycle.AtlasMap coframes.fixed.slice coframes'.fixed.slice f where
  change i j x := g i j (z₀,x)
  compat i k j l x hi hk hj hl := by
    rw [coframes.fixed_slice i k x ⟨hi,hk⟩, coframes'.fixed_slice j l (f x) ⟨hj,hl⟩]
    exact d.atlas.compat i k j l (z₀,x) hi hk hj hl

theorem continuous_atZero (i : ChartIndex) (j : J') :
    ContinuousOn (d.atZero.change i j) (cover i ∩ f ⁻¹' U' j) :=
  (d.local_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx)

end StripMap

end Wormholes.PinPlus.PinC.TimeDependentCoframes

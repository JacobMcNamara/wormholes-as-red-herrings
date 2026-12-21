module

public import Wormholes.PinCStripChain

/-!
# Composition of changes of coupled collar charts

The product of the two multipliers is computed using any intermediate
chart containing the point. Independence permits a fixed chart near
each point when proving continuity and the connection equation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Set Filter
open scoped Topology

variable {V M VectorSpace ChartIndex M' E' J' M'' E'' J'' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {b b' b'' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'} {U'' : J'' → Set M''}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {c'' : TimeDependentCoframes V E'' U'' b''}
  {h : b ≤ b'} {h' : b' ≤ b''} {f : M → M'} {f' : M' → M''}
  (d : StripMap coframes coframes' h f) (e : StripMap coframes' c'' h' f')

local notation "stripMap" => stripBase h f
local notation "nextStripMap" => stripBase h' f'
local notation "stripBase" => stripBase (h.trans h') (f' ∘ f)


variable (base' : M' → J') (hb' : ∀ x, x ∈ U' (base' x))

local notation "D" => d.atlas.change
local notation "L" => e.atlas.change

/-- The product of the local multipliers on a mixed overlap is
independent of the intermediate chart. -/
theorem product_independent (i : ChartIndex) (k l : J') (j : J'') (p : Times b × M)
    (hi : p.2 ∈ cover i) (hk : f p.2 ∈ U' k) (hl : f p.2 ∈ U' l)
    (hj : f' (f p.2) ∈ U'' j) :
    L k j (stripMap p) * D i k p = L l j (stripMap p) * D i l p := by
  have hd := d.atlas.compat i i k l p hi hi hk hl
  have he := e.atlas.compat k l j j (stripMap p) hk hl hj hj
  rw [coframes.atlas.transition_self i p hi, mul_one] at hd
  rw [c''.atlas.transition_self j _ hj, one_mul] at he
  rw [he, mul_assoc, hd]

include hb' in
/-- Cocycle map obtained by selecting one intermediate chart at each point. -/
def compAtlas : Cocycle.AtlasMap coframes.atlas c''.atlas stripBase where
  change i j p := L (base' (f p.2)) j (stripMap p) * D i (base' (f p.2)) p
  compat i i' j j' p hi hi' hj hj' := by
    let k := base' (f p.2)
    have hk : f p.2 ∈ U' k := hb' _
    have hd := d.atlas.compat i i' k k p hi hi' hk hk
    have he := e.atlas.compat k k j j' (stripMap p) hk hk hj hj'
    rw [coframes'.atlas.transition_self k _ hk, one_mul] at hd
    rw [coframes'.atlas.transition_self k _ hk, mul_one] at he
    change c''.atlas.transition j j' (nextStripMap (stripMap p)) * (L k j (stripMap p) * D i k p) =
      L k j' (stripMap p) * D i' k p * coframes.atlas.transition i i' p
    rw [← mul_assoc, he, hd, mul_assoc]

local notation "K" => Cocycle.AtlasMap.change (d.compAtlas e base' hb')

include hb' in
theorem compAtlas_eventually (i : ChartIndex) (k : J') (j : J'') (p : Times b × M)
    (hi : p.2 ∈ cover i) (hk : f p.2 ∈ U' k) (hj : f' (f p.2) ∈ U'' j) :
    (K i j) =ᶠ[𝓝 p] fun q => L k j (stripMap q) * D i k q := by
  filter_upwards [((coframes.isOpen i).preimage continuous_snd).mem_nhds hi,
    ((coframes'.isOpen k).preimage (d.cont.comp continuous_snd)).mem_nhds hk,
    ((c''.isOpen j).preimage ((e.cont.comp d.cont).comp continuous_snd)).mem_nhds hj]
    with q hq hk' hj'
  exact d.product_independent e i _ k j q hq (hb' _) hk' hj'

theorem comp_local_cont (i : ChartIndex) (j : J'') :
    ContinuousOn (K i j) (tubeSets cover b i ∩ stripBase ⁻¹' tubeSets U'' b'' j) := by
  intro p hp
  let k := base' (f p.2)
  have hk : f p.2 ∈ U' k := hb' _
  have hd : ContinuousAt (D i k) p := (d.local_cont i k).continuousAt
    ((((coframes.isOpen i).preimage continuous_snd).inter
      ((coframes'.isOpen k).preimage (d.cont.comp continuous_snd))).mem_nhds ⟨hp.1,hk⟩)
  have he : ContinuousAt (L k j) (stripMap p) := (e.local_cont k j).continuousAt
    ((((coframes'.isOpen k).preimage continuous_snd).inter
      ((c''.isOpen j).preimage (e.cont.comp continuous_snd))).mem_nhds ⟨hk,hp.2⟩)
  exact (((he.comp (continuous_stripBase h d.cont).continuousAt).mul hd).congr_of_eventuallyEq
    (d.compAtlas_eventually e base' hb' i k j p hp.1 hk hp.2)).continuousWithinAt

theorem comp_connection (i : ChartIndex) (j : J'') (p : ℝ → Times b × M) (s : ℝ)
    (u : ℝ × VectorSpace) (v : ℝ × E'') (hi : (p s).2 ∈ cover i) (hj : f' (f (p s).2) ∈ U'' j)
    (hp : ContinuousAt p s) (hu : HasDerivAt (inChart (coframes.chart i) ∘ p) u s)
    (hv : HasDerivAt (inChart (c''.chart j) ∘ stripBase ∘ p) v s) :
    HasDerivAt (fun r => (determinantCharacter V (K i j (p r)) : ℂ))
      (↑(coframes.connectionForm i (inChart (coframes.chart i) (p s)) u -
          c''.connectionForm j (inChart (c''.chart j) (stripBase (p s))) v) *
        Complex.I * (determinantCharacter V (K i j (p s)) : ℂ)) s := by
  let k := base' (f (p s).2)
  have hk : f (p s).2 ∈ U' k := hb' _
  have hw := d.inChart_deriv i k p s u hi hk hp hu
  have hd := d.connection i k p s u _ hi hk hp hu hw
  have he := e.connection k j (stripMap ∘ p) s _ v hk hj
    ((continuous_stripBase h d.cont).continuousAt.comp hp) hw hv
  have heq : (fun r => (determinantCharacter V (K i j (p r)) : ℂ)) =ᶠ[𝓝 s]
      fun r => (determinantCharacter V (L k j (stripMap (p r))) : ℂ) * (determinantCharacter V (D i k (p r)) :
        ℂ) := by
    filter_upwards [hp.eventually (d.compAtlas_eventually e base' hb' i k j (p s) hi hk hj)]
      with r hr
    rw [hr, map_mul, Circle.coe_mul]
  rw [heq.eq_of_nhds]
  exact (connection_product hd he).congr_of_eventuallyEq heq

/-- Composition on nested strips. The selected chart determines only
the off-domain values of the resulting family of multipliers. -/
def comp : StripMap coframes c'' (h.trans h') (f' ∘ f) where
  cont := e.cont.comp d.cont
  atlas := d.compAtlas e base' hb'
  local_cont := d.comp_local_cont e base' hb'
  spatial i j x hx hz :=
    (d.spatial_chain e i (base' (f x)) j x hx (hb' _) hz).differentiableAt
  tangent i j p hi hj r v := by
    let k := base' (f p.2)
    have hk : f p.2 ∈ U' k := hb' _
    change frame V (L k j (stripMap p) * D i k p) (coframes.coframeAt i p (r,v)) = _
    rw [map_mul, comp_frame, d.tangent i k p hi hk, e.tangent k j (stripMap p) hk hj,
      (d.spatial_chain e i k j p.2 hi hk hj).fderiv]
    rfl
  connection := d.comp_connection e base' hb'

theorem comp_change (i : ChartIndex) (j : J'') (p : Times b × M) :
    (d.comp e base' hb').atlas.change i j p =
      L (base' (f p.2)) j (stripMap p) * D i (base' (f p.2)) p := rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

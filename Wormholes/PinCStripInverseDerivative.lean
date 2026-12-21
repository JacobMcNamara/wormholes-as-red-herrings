module

public import Wormholes.PinCStripMap
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Invertibility of the spatial derivative of a collar chart map

The ordinary frame transformation identifies the full tangent map
with an isomorphism. Restricting to vectors with zero time component
gives an isomorphism of the spatial tangent spaces. A homeomorphism on
the base therefore already has a differentiable inverse in coordinates.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Set Filter
open scoped Topology

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b}
    {f : M → M'}
  (d : StripMap coframes coframes' le_rfl f) (hf : IsHomeomorph f)

local notation "r₀" => hf.homeomorph.symm
local notation "stripBase" => stripBase (le_refl b) f


private theorem spatial_factor (a : VectorSpace →L[ℝ] E') (k : (ℝ × VectorSpace) ≃L[ℝ] (ℝ × E'))
    (hk : ∀ t u, k (t,u) = (t,a u)) : ∃ l : VectorSpace ≃L[ℝ] E', (l : VectorSpace →L[ℝ] E') = a := by
  let a' := (ContinuousLinearMap.snd ℝ ℝ VectorSpace).comp
    (k.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E'))
  have hl : Function.LeftInverse a' a := by
    intro u
    change (k.symm (0,a u)).2 = u
    rw [← hk, ContinuousLinearEquiv.symm_apply_apply]
  have hr : Function.RightInverse a' a := by
    intro v
    have he : k (k.symm (0,v)) = (0,v) := k.apply_symm_apply _
    have h := hk (k.symm (0,v)).1 (k.symm (0,v)).2
    exact congrArg Prod.snd (h.symm.trans he)
  exact ⟨ContinuousLinearEquiv.equivOfInverse a a' hl hr, rfl⟩

include d in
theorem spatial_isomorphism (i : ChartIndex) (j : J') (x : M) (hx : x ∈ cover i) (hy : f x ∈ U' j) :
    ∃ l : VectorSpace ≃L[ℝ] E', HasFDerivAt (coframes'.chart j ∘ f ∘ (coframes.chart i).symm)
      (l : VectorSpace →L[ℝ] E') (coframes.chart i x) := by
  let p := (zeroTime coframes.width,x)
  let k := ((coframes.coframeAt i p).trans (frame V (d.atlas.change i j p)).toContinuousLinearEquiv).trans
    (coframes'.coframeAt j (stripBase p)).symm
  let a := fderiv ℝ (coframes'.chart j ∘ f ∘ (coframes.chart i).symm) (coframes.chart i x)
  have hk (t : ℝ) (u : VectorSpace) : k (t,u) = (t,a u) := by
    change (coframes'.coframeAt j (stripBase p)).symm (frame V (d.atlas.change i j p) (coframes.coframeAt i p (t,u))) = _
    rw [d.tangent i j p hx hy, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨l,hl⟩ := spatial_factor a k hk
  refine ⟨l,?_⟩
  rw [hl]
  exact (d.spatial i j x hx hy).hasFDerivAt

include d in
theorem inverse_spatial (j : J') (i : ChartIndex) (y : M') (hy : y ∈ U' j) (hx : r₀ y ∈ cover i) :
    DifferentiableAt ℝ (coframes.chart i ∘ r₀ ∘ (coframes'.chart j).symm) (coframes'.chart j y) ∧
    ∀ v : E', fderiv ℝ (coframes'.chart j ∘ f ∘ (coframes.chart i).symm) (coframes.chart i (r₀ y))
      (fderiv ℝ (coframes.chart i ∘ r₀ ∘ (coframes'.chart j).symm) (coframes'.chart j y) v) = v := by
  have hr : ∀ z, f (r₀ z) = z := hf.homeomorph.apply_symm_apply
  have hy' : y ∈ (coframes'.chart j).source := (coframes'.source j).symm ▸ hy
  have hx' : r₀ y ∈ (coframes.chart i).source := (coframes.source i).symm ▸ hx
  have hm : (r₀ ∘ (coframes'.chart j).symm) (coframes'.chart j y) = r₀ y := by
    rw [Function.comp_apply, (coframes'.chart j).left_inv hy']
  let ψ := coframes.chart i ∘ r₀ ∘ (coframes'.chart j).symm
  let φ := coframes'.chart j ∘ f ∘ (coframes.chart i).symm
  have hψ : ψ (coframes'.chart j y) = coframes.chart i (r₀ y) := congrArg (coframes.chart i) hm
  have hm' : (r₀ ∘ (coframes'.chart j).symm) (coframes'.chart j y) ∈ (coframes.chart i).source := hm.symm ▸ hx'
  have hc := (r₀).continuous.continuousAt.comp
    ((coframes'.chart j).symm.continuousAt ((coframes'.chart j).map_source hy'))
  have hg : ContinuousAt ψ (coframes'.chart j y) := ((coframes.chart i).continuousAt hm').comp hc
  have hid : ∀ᶠ z in 𝓝 (coframes'.chart j y), φ (ψ z) = z := by
    filter_upwards [hc.preimage_mem_nhds ((coframes.chart i).open_source.mem_nhds hm'),
      (coframes'.chart j).open_target.mem_nhds ((coframes'.chart j).map_source hy')] with z hz hz'
    have hi : r₀ ((coframes'.chart j).symm z) ∈ (coframes.chart i).source := hz
    simp only [φ, ψ, Function.comp_apply, (coframes.chart i).left_inv hi, hr,
      (coframes'.chart j).right_inv hz']
  obtain ⟨l,hl⟩ := d.spatial_isomorphism i j (r₀ y) hx (by rwa [hr])
  have hl' : HasFDerivAt φ (l : VectorSpace →L[ℝ] E') (ψ (coframes'.chart j y)) := by rwa [hψ]
  have hd := hl'.of_local_left_inverse hg hid
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  rw [hl.fderiv, hd.fderiv]
  exact l.apply_symm_apply v

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

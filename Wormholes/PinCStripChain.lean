module

public import Wormholes.PinCStripMap

/-!
# Differential laws for consecutive changes of strip charts

The spatial chain rule uses the intermediate chart only near the point.
The time coordinate is unchanged. For the line equation the intermediate
connection term cancels by the product rule.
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


include d in
theorem inChart_deriv (i : ChartIndex) (k : J') (p : ℝ → Times b × M) (s : ℝ) (u : ℝ × VectorSpace)
    (hx : (p s).2 ∈ cover i) (hy : f (p s).2 ∈ U' k) (hp : ContinuousAt p s)
    (hu : HasDerivAt (inChart (coframes.chart i) ∘ p) u s) :
    HasDerivAt (inChart (coframes'.chart k) ∘ stripMap ∘ p)
      (u.1, fderiv ℝ (coframes'.chart k ∘ f ∘ (coframes.chart i).symm) (coframes.chart i (p s).2) u.2) s := by
  have ht : HasDerivAt (fun r => (p r).1.val) u.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ VectorSpace).hasFDerivAt.comp_hasDerivAt s hu
  have hv : HasDerivAt (fun r => coframes.chart i (p r).2) u.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ VectorSpace).hasFDerivAt.comp_hasDerivAt s hu
  have hd := (d.spatial i k _ hx hy).hasFDerivAt.comp_hasDerivAt s hv
  apply (ht.prodMk hd).congr_of_eventuallyEq
  filter_upwards [hp.snd.preimage_mem_nhds ((coframes.isOpen i).mem_nhds hx)] with r hr
  refine Prod.ext rfl ?_
  have hr' : (p r).2 ∈ (coframes.chart i).source := (coframes.source i).symm ▸ (show (p r).2 ∈ cover i from hr)
  exact congrArg (coframes'.chart k ∘ f) ((coframes.chart i).left_inv hr').symm

include d e in
theorem spatial_chain (i : ChartIndex) (k : J') (j : J'') (x : M)
    (hx : x ∈ cover i) (hy : f x ∈ U' k) (hz : f' (f x) ∈ U'' j) :
    HasFDerivAt (c''.chart j ∘ (f' ∘ f) ∘ (coframes.chart i).symm)
      ((fderiv ℝ (c''.chart j ∘ f' ∘ (coframes'.chart k).symm) (coframes'.chart k (f x))).comp
        (fderiv ℝ (coframes'.chart k ∘ f ∘ (coframes.chart i).symm) (coframes.chart i x)))
          (coframes.chart i x) := by
  have hx' : x ∈ (coframes.chart i).source := (coframes.source i).symm ▸ hx
  have hd := (d.spatial i k x hx hy).hasFDerivAt
  have he := (e.spatial k j (f x) hy hz).hasFDerivAt
  let a := coframes'.chart k ∘ f ∘ (coframes.chart i).symm
  have ha : a (coframes.chart i x) = coframes'.chart k (f x) := by
    simp only [a, Function.comp_apply, (coframes.chart i).left_inv hx']
  rw [← ha] at he
  have h₁ := he.comp (coframes.chart i x) hd
  rw [ha] at h₁
  refine h₁.congr_of_eventuallyEq ?_
  have hc := d.cont.continuousAt.comp ((coframes.chart i).symm.continuousAt ((coframes.chart i).map_source hx'))
  have hk : (f ∘ (coframes.chart i).symm) (coframes.chart i x) ∈ U' k := by
    rwa [Function.comp_apply, (coframes.chart i).left_inv hx']
  filter_upwards [hc.preimage_mem_nhds ((coframes'.isOpen k).mem_nhds hk)] with z hz'
  exact congrArg (c''.chart j ∘ f') ((coframes'.chart k).left_inv ((coframes'.source k).symm ▸ hz')).symm

/-- Cancellation of the intermediate connection in the determinant character. -/
theorem connection_product {a u v : ℝ} {l m : ℝ → ℂ} {s : ℝ}
    (hl : HasDerivAt l (↑(a - u) * Complex.I * l s) s)
    (hm : HasDerivAt m (↑(u - v) * Complex.I * m s) s) :
    HasDerivAt (fun t => m t * l t) (↑(a - v) * Complex.I * (m s * l s)) s := by
  convert hm.mul hl using 1
  simp only [Complex.ofReal_sub]
  ring

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

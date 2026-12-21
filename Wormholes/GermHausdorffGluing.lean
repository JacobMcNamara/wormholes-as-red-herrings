module

public import Wormholes.GermDoubleHausdorff
public import Wormholes.GermSmooth

/-!
# Shrinking the domain of a smooth gluing map to a Hausdorff gluing

First restrict the representative so that it is smooth in both
directions on the entire overlap. Then choose an overlap whose graph
has no extra limit pairs near the product of the two compact regions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S K : Set X} {T L : Set Y} {p : Map S T}
open scoped Manifold ContDiff
variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} [ChartedSpace ModelSpace X]
    [ChartedSpace ModelSpace Y]

theorem Map.Smooth.smooth_patch (hp : p.Smooth smoothModel smoothModel) :
    ∃ e : OpenPartialHomeomorph X Y, S ⊆ e.source ∧ EqOn e p.partialHomeomorph e.source ∧
      ContMDiffOn smoothModel smoothModel ∞ e e.source ∧ ContMDiffOn smoothModel smoothModel ∞ e.symm
        e.target := by
  obtain ⟨U,hU,hS,_,hf⟩ := hp.open_source
  obtain ⟨V,hV,hT,_,hg⟩ := hp.open_target
  let e := ((p.partialHomeomorph.restrOpen U hU).symm.restrOpen V hV).symm
  exact ⟨e,fun x hx => ⟨⟨p.source hx,hS hx⟩,hT (p.maps hx)⟩,
    fun _ _ => rfl,hf.mono (fun _ h => h.1.2),hg.mono inter_subset_right⟩

theorem Map.Smooth.prepare [RegularSpace X] [T2Space Y]
    (hp : p.Smooth smoothModel smoothModel) (hK : IsCompact K) (hL : IsCompact L) (hS : IsCompact S)
    (hm : ∀ᶠ x in 𝓝ˢ S, x ∈ K → p.partialHomeomorph x ∈ L → x ∈ S) :
    ∃ (e : OpenPartialHomeomorph X Y) (U : Set X) (V : Set Y),
      IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ S ⊆ e.source ∧ EqOn e p.partialHomeomorph e.source ∧
      (∀ x ∈ e.source, x ∈ K → e x ∈ L → x ∈ S) ∧ Double.GraphClosed e U V ∧
      ContMDiffOn smoothModel smoothModel ∞ e e.source ∧ ContMDiffOn smoothModel smoothModel ∞ e.symm
        e.target := by
  obtain ⟨f,hs,eq,hf,hg⟩ := hp.smooth_patch
  have hh : ∀ᶠ x in 𝓝ˢ S, x ∈ K → f x ∈ L → x ∈ S := by
    filter_upwards [hm,f.open_source.mem_nhdsSet.mpr hs] with x hx h
    rw [eq h]
    exact hx
  obtain ⟨W,U,V,hw,hu,hv,hsw,hws,hku,hlv,he,hc⟩ := shrink_graph f hK hL hS hs hh
  let e := f.restrOpen W hw
  have ee : e.source = W := inter_eq_self_of_subset_right hws
  refine ⟨e,U,V,hu,hv,hku,hlv,fun x hx => ⟨hs hx,hsw hx⟩,fun _ hx => eq hx.1,
    fun x hx => he x hx.2,?_,hf.mono inter_subset_left,hg.mono inter_subset_left⟩
  unfold Double.GraphClosed
  rw [ee]
  exact hc

end Wormholes.Spatial.Germ

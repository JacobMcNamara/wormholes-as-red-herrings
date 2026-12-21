module

public import Wormholes.SourceDoubleTransition
public import Wormholes.GermDoubleHausdorff

/-!
# A transition with closed graph near the compact subsets

On the whole common image, meeting both subsets forces membership in
the specified common boundary. We shrink this image around the common boundary so the only
limit pairs near the subsets are actual identifications.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Filter Set
open scoped Manifold ContDiff Topology

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {S X Y : Spacetime.{u} smoothModel}

theorem shrink_transition [LocallyCompactSpace ModelSpace] (p : S ⟶ X) (q : S ⟶ Y)
    {D : Set S.space} {K : Set X.space} {L : Set Y.space}
    (hD : IsCompact D) (hK : IsCompact K) (hL : IsCompact L) (hne : D.Nonempty)
    (hp : Function.Injective p.toFun) (hq : Function.Injective q.toFun)
    (hm : ∀ z, p z ∈ K → q z ∈ L → z ∈ D) :
    ∃ (e : OpenPartialHomeomorph X.space Y.space) (U : Set X.space) (V : Set Y.space),
      ContMDiffOn smoothModel smoothModel ∞ e e.source ∧ ContMDiffOn smoothModel smoothModel ∞ e.symm e.target ∧
      e.source ⊆ Set.range p.toFun ∧ (∀ z ∈ D, p z ∈ e.source) ∧
      (∀ z, p z ∈ e.source → e (p z) = q z) ∧
      IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ Double.GraphClosed e U V := by
  obtain ⟨f,hs,_,he,hf,hg⟩ := transition_exists p q hp hq hne.to_type
  have hi : p.toFun '' D ⊆ f.source := hs.symm ▸ image_subset_range p.toFun D
  have hh : ∀ᶠ x in 𝓝ˢ (p.toFun '' D), x ∈ K → f x ∈ L → x ∈ p.toFun '' D := by
    filter_upwards [f.open_source.mem_nhdsSet.mpr hi] with x hx
    rw [hs] at hx
    obtain ⟨z,rfl⟩ := hx
    exact fun hk hl => mem_image_of_mem p.toFun (hm z hk ((he z) ▸ hl))
  obtain ⟨W,U,V,hw,hu,hv,hsw,hws,hku,hlv,_,hc⟩ :=
    shrink_graph f hK hL (hD.image p.continuous) hi hh
  let e := f.restrOpen W hw
  have ee : e.source = W := inter_eq_self_of_subset_right hws
  refine ⟨e,U,V,hf.mono inter_subset_left,hg.mono inter_subset_left,
    fun _ hx => hs ▸ hx.1, fun z hz => ?_, fun z _ => he z,hu,hv,hku,hlv,?_⟩
  · exact ee.symm ▸ hsw (mem_image_of_mem p.toFun hz)
  · unfold Double.GraphClosed
    rw [ee]
    exact hc

end Wormholes.Spatial.Germ.Spacetime

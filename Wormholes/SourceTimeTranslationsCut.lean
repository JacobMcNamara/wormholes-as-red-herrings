module

public import Wormholes.SourceTimeTranslationsBack
public import Wormholes.SourceGermCutChart
public import Wormholes.SourceGermCutRegion

/-!
# Cutting off an outgoing strip while retaining all incoming points

The outgoing boundary map determines a choice of collar and a
smaller region. One bound ε > 0 works for all 0 < t < ε, including
when the outgoing boundary is empty.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

open Set Filter
open scoped Topology
universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace TimeTranslationsOnProduct
variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

structure Cut (translations : TimeTranslationsOnProduct sources SpatialFactor) (X : sources.GermRep)
    (U : Set X.ambient.base.space) (t : ℝ) where
  pos : 0 < t
  chart : Chart translations.ambient translations.zeroSlice.carrier X
  inj : Function.Injective chart.app.base.toFun
  inside : (translations.band t).carrier ⊆ chart.dom
  coreSet : Set X.ambient.base.space
  compact : IsCompact coreSet
  away : Disjoint U (chart.imageSet (translations.band t).carrier)
  cover : X.carrier = coreSet ∪ chart.imageSet (translations.band t).carrier
  meet : coreSet ∩ chart.imageSet (translations.band t).carrier = chart.imageSet (translations.cutSlice
    t).carrier
  boundary : frontier coreSet = U ∪ chart.imageSet (translations.cutSlice t).carrier
  local_side : ∀ z : chart.dom, z.val ∈ (translations.cutSlice t).carrier →
    ∀ᶠ y : chart.dom in 𝓝 z, chart.app.base y ∈ coreSet ↔ (translations.coordinates y.val).1 ≤ -t

theorem cuts [CompactSpace SpatialFactor] (f : germOf translations.zeroSlice ⟶ germOf X)
    (hf : Function.Injective (point f))
    (ho : OmitsSide f (translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future))
    {U : Set X.ambient.base.space} (hU : IsCompact U) (hd : Disjoint U (spatialImage f))
    (hX : IsCompact X.carrier) (he : frontier X.carrier = U ∪ spatialImage f) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t < a → ∃ c : translations.Cut X U t, c.chart.germ = f := by
  obtain ⟨p,hp,hi,a,ha,hu⟩ := cut_chart translations.ambient translations.coordinates f hf ho hU hd
  refine ⟨a,ha,fun t ht hta => ?_⟩
  rw [← hp] at he
  obtain ⟨K,hk,hw,hc,hm,hb,hl⟩ := p.cut_region translations.coordinates hi hu hX he ht hta
  have hband : (translations.band t).carrier ⊆ p.dom := by
    intro x hx
    have hh : (translations.coordinates x).1 ∈ Icc (-t) 0 := hx.1
    exact (hu x ⟨(neg_lt_neg hta).trans_le hh.1,hh.2.trans_lt ha⟩).choose
  refine ⟨⟨ht,p,hi,hband,K,hk,hw,hc,hm,hb,?_⟩,hp⟩
  intro z hz
  have htime : (translations.coordinates z.val).1 ∈ Ioo (-a) a := by
    rw [show (translations.coordinates z.val).1 = -t from hz.1]
    exact ⟨neg_lt_neg hta,(neg_neg_of_pos ht).trans ha⟩
  have hcont : Continuous (fun x : p.dom => (translations.coordinates x.val).1) :=
    (translations.coordinates.continuous.comp continuous_subtype_val).fst
  filter_upwards [(hcont.tendsto z).eventually (isOpen_Ioo.eventually_mem htime)] with y hy
  exact hl y hy

end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep

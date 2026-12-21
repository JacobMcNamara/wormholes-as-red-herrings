module

public import Wormholes.SourceShortCollar

/-!
# Removing a short collar in the original germ of spacetime

An arbitrary closed set away from the boundary component can be avoided.
In particular, for a finite family one can keep the short cylinders inside
pairwise disjoint open neighborhoods.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
variable {K L R : Set N.base.space} {s t : ℝ}
local notation "germOf" => Functor.obj (germs sources)


open Filter Topology
open scoped Topology
variable {translations} {X : sources.GermRep} {U V : Set X.ambient.base.space}

structure Cut (translations : LocalTimeTranslations (sources := sources) N timeCoordinate) (X : sources.GermRep)
    (U V : Set X.ambient.base.space) (t : ℝ) where
  short : translations.Short t
  chart : Chart N translations.zeroSlice.carrier X
  inj : Function.Injective chart.app.base.toFun
  inside : (translations.band t).carrier ⊆ chart.dom
  coreSet : Set X.ambient.base.space
  compact : IsCompact coreSet
  away : Disjoint V (chart.imageSet (translations.band t).carrier)
  cover : X.carrier = coreSet ∪ chart.imageSet (translations.band t).carrier
  meet : coreSet ∩ chart.imageSet (translations.band t).carrier = chart.imageSet (translations.face t).carrier
  boundary : frontier coreSet = U ∪ chart.imageSet (translations.face t).carrier
  local_side : ∀ z : chart.dom, z.val ∈ (translations.face t).carrier →
    ∀ᶠ y : chart.dom in 𝓝 z, chart.app.base y ∈ coreSet ↔ (timeCoordinate.coord y.val).1 ≤ -t

theorem cuts [CompactSpace SpatialFactor] [Nonempty SpatialFactor] (f : germOf translations.zeroSlice ⟶ germOf X)
    (hf : Function.Injective (point f))
    (ho : OmitsSide f (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).future))
    (hv : IsClosed V) (hd : Disjoint V (spatialImage f)) (hu : U ⊆ V)
    (hX : IsCompact X.carrier) (he : frontier X.carrier = U ∪ spatialImage f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ _ : translations.Short t, ∃ m : translations.Cut X U V t, m.chart.germ = f := by
  obtain ⟨p,rfl,hi⟩ := Chart.exists_embedding translations.zeroSlice_compact f hf
  obtain ⟨b⟩ := ‹Nonempty SpatialFactor›
  obtain ⟨z,hz⟩ := timeCoordinate.cover (show (0,b) ∈ Cylinder.zero SpatialFactor from rfl)
  have hz' : z ∈ translations.zeroSlice.carrier := congrArg Prod.fst hz
  let _ : Nonempty X.ambient.base.space := ⟨p.app.base (⟨z,p.covers hz'⟩ : p.dom)⟩
  let e := collar p hi
  rw [← collar_zero p hi] at he hd
  obtain ⟨a,ha,hs,hk,hw⟩ := exists_collarWidth (collar_covers p hi)
    (collar_side p hi ho) hv hd
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨a,ha,fun t ht h => ?_⟩
  have hb : Icc (-t) 0 ×ˢ univ ⊆ e.source := by
    intro y hy
    exact hs ⟨⟨(neg_lt_neg ht.2).trans_le hy.1.1,hy.1.2.trans_lt ha⟩,hy.2⟩
  have hm : {-t} ×ˢ (univ : Set SpatialFactor) ⊆ e.source :=
    (prod_mono_left (singleton_subset_iff.mpr (left_mem_Icc.mpr (neg_nonpos.mpr h.pos.le)))).trans hb
  have he₁ : p.imageSet (translations.band t).carrier = collarBand e t := (collar_image p hi hb).symm
  have he₂ : p.imageSet (translations.face t).carrier = collarCutSlice e t := (collar_image p hi hm).symm
  have haw := hw t h.pos ht.2
  refine ⟨⟨h,p,hi,collar_inside p hi hb,collarCut X.carrier e a t,
    isCompact_collarCut hX hs ht.2,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [he₁]
    exact haw
  · rw [he₁]
    exact (collarCut_union_band hk h.pos ht.2).symm
  · rw [he₁,he₂]
    exact collarCut_inter_band hk hs h.pos ht.2
  · rw [he₂]
    exact frontier_collarCut hX he hs hk (haw.mono_left hu) h.pos ht.2
  · intro x hx
    have htime : (chartCoord p x).1 ∈ Ioo (-a) a := by
      rw [show (chartCoord p x).1 = -t from hx]
      exact ⟨neg_lt_neg ht.2,(neg_neg_of_pos h.pos).trans ha⟩
    filter_upwards [((open_chartCoord p).continuous.fst.tendsto x).eventually
      (isOpen_Ioo.eventually_mem htime)] with y hy
    rw [← collar_apply p hi y]
    exact mem_collarCut_iff hk hs h.pos ht.2 hy (chartCoord p y).2

end LocalTimeTranslations
end Wormholes.Source.SmoothStack

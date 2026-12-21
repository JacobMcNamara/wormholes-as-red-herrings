module

public import Wormholes.SourceShortCylinderRegion
public import Wormholes.SourceGermCarries

/-!
# Ends of a local interval and their collar directions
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


open Filter
open scoped Topology
variable {translations}

theorem image_start (h : translations.Short t) : spatialImage (start h) = translations.zeroSlice.carrier := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (congrArg Prod.fst (start_coord h z)).trans (show (timeCoordinate.coord z.val).1 = 0 from z.property)
  · exact fun hx => ⟨⟨x,hx⟩,point_map_val _ _⟩

theorem image_finish (h : translations.Short t) : spatialImage (finish h) = {x | (timeCoordinate.coord x).1 =
    t} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact congrArg Prod.fst (finish_coord h z)
  · intro hx
    obtain ⟨z,hz⟩ := timeCoordinate.cover (show (0,(timeCoordinate.coord x).2) ∈ Cylinder.zero
      SpatialFactor from rfl)
    let w : translations.zeroSlice.carrier := ⟨z,congrArg Prod.fst hz⟩
    refine ⟨w,timeCoordinate.embedding.injective ((finish_coord h w).trans ?_)⟩
    have h₂ := congrArg Prod.snd hz
    exact Prod.ext (show (timeCoordinate.coord x).1 = t from hx).symm h₂

theorem separate (h : translations.Short t) :
    Disjoint (spatialImage (start h)) (spatialImage (finish h)) := by
  rw [image_start,image_finish]
  exact disjoint_left.mpr fun _ hx hy => h.pos.ne ((show _ = (0 : ℝ) from hx).symm.trans hy)

theorem boundary (h : translations.Short t) :
    frontier (translations.cylinderRegion t).carrier = spatialImage (start h) ∪ spatialImage (finish h) := by
  rw [image_start,image_finish]
  change frontier (timeCoordinate.coord ⁻¹' Cylinder.region t SpatialFactor) = _
  rw [← timeCoordinate.embedding.isOpenMap.preimage_frontier_eq_frontier_preimage
    timeCoordinate.embedding.continuous,
    Cylinder.frontier_region t SpatialFactor h.pos]
  rfl

theorem start_omits (h : translations.Short t) :
    OmitsSide (start h) (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).past) := by
  apply OmitsSide.of_eventually (𝟙 translations.zeroSlice) ((shrink sources).id_mem translations.zeroSlice)
    (enlarge N h.zeroSlice_in) (by rw [CategoryTheory.Functor.map_id,Category.id_comp]; rfl)
  intro z hz
  filter_upwards [(timeCoordinate.embedding.continuous.tendsto z).eventually
    (Cylinder.region_incoming t SpatialFactor h.pos (timeCoordinate.coord z) hz)] with w hw
  change timeCoordinate.coord w ∈ Cylinder.region t SpatialFactor ↔ ¬(timeCoordinate.coord w).1 < 0
  exact (show timeCoordinate.coord w ∈ Cylinder.region t SpatialFactor ↔ 0 ≤
    (timeCoordinate.coord w).1 from hw).trans not_lt.symm

theorem finish_omits (h : translations.Short t) :
    OmitsSide (finish h) (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).future) := by
  let p := translations.translationChart h.to_end
  apply OmitsSide.of_eventually (translations.zeroSlice.incl p.dom) (translations.zeroSlice.incl_shrink _
    p.covers)
    p.leg p.incl_germ
  intro z hz
  have he : (timeCoordinate.coord ((translations.translateOnOverlap t).base z)).1 = t := by
    erw [translations.coord t z,Spacetime.TimeCoordinate.translate,show (timeCoordinate.coord z.val).1 =
      0 from hz,add_zero]
  filter_upwards [((timeCoordinate.embedding.continuous.comp (translations.translateOnOverlap
    t).base.continuous).tendsto z).eventually
    (Cylinder.region_outgoing t SpatialFactor h.pos _ he)] with w hw
  change timeCoordinate.coord ((translations.translateOnOverlap t).base w) ∈ Cylinder.region t SpatialFactor ↔
    ¬0 < (timeCoordinate.coord w.val).1
  refine (show timeCoordinate.coord ((translations.translateOnOverlap t).base w) ∈ Cylinder.region t
    SpatialFactor ↔
    (timeCoordinate.coord ((translations.translateOnOverlap t).base w)).1 ≤ t from hw).trans ?_
  erw [translations.coord t w]
  simp [Spacetime.TimeCoordinate.translate]

end LocalTimeTranslations
end Wormholes.Source.SmoothStack

module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermCarries

/-!
# The ends and the entire frontier of a cylinder with time translations region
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

open Set Filter
open scoped Topology
universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace TimeTranslationsOnProduct
variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

theorem start_omits (ht : 0 < t) :
    OmitsSide (translations.start ht) (translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).past) := by
  apply OmitsSide.of_eventually (𝟙 translations.zeroSlice) ((shrink sources).id_mem translations.zeroSlice)
    (translations.incomingInclusion ht) (by rw [CategoryTheory.Functor.map_id,Category.id_comp]; rfl)
  intro z hz
  filter_upwards [(translations.coordinates.continuous.tendsto z).eventually
    (Cylinder.region_incoming t SpatialFactor ht (translations.coordinates z) hz)] with w hw
  change translations.coordinates w ∈ Cylinder.region t SpatialFactor ↔ ¬(translations.coordinates w).1 < 0
  exact (show translations.coordinates w ∈ Cylinder.region t SpatialFactor ↔ 0 ≤
    (translations.coordinates w).1 from hw).trans not_lt.symm

theorem finish_omits (ht : 0 < t) :
    OmitsSide (translations.finish ht) (translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future) := by
  apply OmitsSide.of_eventually (𝟙 translations.zeroSlice) ((shrink sources).id_mem translations.zeroSlice)
    (translations.outgoingInclusion ht) (by rw [CategoryTheory.Functor.map_id,Category.id_comp]; rfl)
  intro z hz
  have he : (translations.coordinates ((translations.timeTranslation t).base z)).1 = t := by
    rw [translations.coord,show (translations.coordinates z).1 = 0 from hz,add_zero]
  filter_upwards [((translations.coordinates.continuous.comp (translations.timeTranslation
    t).base.continuous).tendsto z).eventually
    (Cylinder.region_outgoing t SpatialFactor ht _ he)] with w hw
  change translations.coordinates ((translations.timeTranslation t).base w) ∈ Cylinder.region t SpatialFactor ↔
    ¬0 < (translations.coordinates w).1
  refine (show translations.coordinates ((translations.timeTranslation t).base w) ∈ Cylinder.region t
    SpatialFactor ↔
    (translations.coordinates ((translations.timeTranslation t).base w)).1 ≤ t from hw).trans ?_
  simp [translations.coord]

theorem separate (ht : 0 < t) :
    Disjoint (spatialImage (translations.start ht)) (spatialImage (translations.finish ht)) := by
  rw [translations.image_start,translations.image_finish]
  exact disjoint_left.mpr fun _ hx hy => ht.ne ((show _ = (0 : ℝ) from hx).symm.trans hy)

theorem boundary (ht : 0 < t) :
    frontier (translations.cylinderRegion t).carrier = spatialImage (translations.start ht) ∪ spatialImage
      (translations.finish ht) := by
  rw [translations.image_start,translations.image_finish]
  change frontier (translations.coordinates ⁻¹' Cylinder.region t SpatialFactor) = _
  rw [← translations.coordinates.preimage_frontier,Cylinder.frontier_region t SpatialFactor ht]
  rfl

end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep

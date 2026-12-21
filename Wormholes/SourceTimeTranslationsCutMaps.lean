module

public import Wormholes.SourceTimeTranslationsCut

/-!
# The 𝓧-preserving local diffeomorphisms on either side of a cut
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

namespace Cut
variable {translations : TimeTranslationsOnProduct sources SpatialFactor} {U : Set X.ambient.base.space}
  (c : translations.Cut X U t)

abbrev core : sources.GermRep := onSet X.ambient c.coreSet

theorem core_sub : c.coreSet ⊆ X.carrier := subset_union_left.trans c.cover.ge

theorem band_sub : c.chart.imageSet (translations.band t).carrier ⊆ X.carrier :=
  subset_union_right.trans c.cover.ge

theorem cutBoundary_sub : c.chart.imageSet (translations.cutSlice t).carrier ⊆ c.coreSet :=
  c.meet.ge.trans inter_subset_left

theorem cutBoundary_inside : (translations.cutSlice t).carrier ⊆ c.chart.dom :=
  (translations.cut_sub c.pos).trans c.inside

def left : germOf c.core ⟶ germOf X := sub X.ambient c.core_sub

def cutBoundary : germOf translations.zeroSlice ⟶ germOf c.core :=
  (translations.earlier t).hom ≫ (c.chart.imageIso c.inj c.cutBoundary_inside).hom ≫
    sub X.ambient c.cutBoundary_sub

def right : germOf (translations.cylinderRegion t) ⟶ germOf X :=
  (translations.back t).hom ≫ (c.chart.imageIso c.inj c.inside).hom ≫ sub X.ambient c.band_sub

theorem agree_on_cut : c.cutBoundary ≫ c.left = translations.start c.pos ≫ c.right := by
  unfold cutBoundary left right
  rw [← Category.assoc (translations.start _),translations.start_back,Category.assoc,Category.assoc,
    Category.assoc,← c.chart.imageIso_sub_assoc]
  erw [sub_comp,sub_comp]

theorem finish_right : translations.finish c.pos ≫ c.right = c.chart.germ := by
  unfold right
  rw [← Category.assoc,translations.finish_back,← c.chart.imageIso_sub_assoc]
  erw [sub_comp,c.chart.imageIso_germ]

theorem omits : OmitsSide c.cutBoundary (translations.coordinates ⁻¹' (Cylinder.sides
    SpatialFactor).future) := by
  apply OmitsSide.pre _ (translations.earlier_future t)
  let D := translations.cutSlice t
  let p := c.chart.imageChart c.cutBoundary_inside
  apply OmitsSide.of_eventually (D.incl c.chart.dom) (D.incl_shrink c.chart.dom c.cutBoundary_inside)
    (p.leg ≫ enlarge X.ambient c.cutBoundary_sub)
  · erw [← Category.assoc,p.incl_germ,CategoryTheory.Functor.map_comp]
    rfl
  · intro z hz
    filter_upwards [c.local_side z hz] with w hw
    exact hw.trans not_lt.symm

end Cut
end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep

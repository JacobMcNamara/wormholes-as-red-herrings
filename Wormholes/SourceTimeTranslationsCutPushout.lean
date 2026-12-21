module

public import Wormholes.SourceTimeTranslationsCutMaps
public import Wormholes.SourceGermImagePushout

/-!
# A cut followed by insertion of the cylinder is a pushout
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

private theorem image_sub {N : sources.XManifold} {K L : Set N.base.space} (h : K ⊆ L) :
    spatialImage (sub N h) = K := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    dsimp only
    rw [point_sub]
    exact z.property
  · exact fun hx => ⟨⟨x,hx⟩,point_sub h _⟩

private theorem iso_pre {S Y Z : sources.GermRep} (e : germOf S ≅ germOf Y) {f : germOf Y ⟶ germOf Z}
    (hf : Function.Injective (point f)) : Function.Injective (point (e.hom ≫ f)) := by
  intro x y h
  rw [point_comp e.hom,point_comp e.hom] at h
  exact (homeomorph e).injective (hf h)

theorem cutBoundary_injective : Function.Injective (point c.cutBoundary) :=
  iso_pre _ (iso_pre _ (sub_injective _))

theorem right_injective : Function.Injective (point c.right) :=
  iso_pre _ (iso_pre _ (sub_injective _))

theorem image_left : spatialImage c.left = c.coreSet := image_sub _

theorem image_right : spatialImage c.right = c.chart.imageSet (translations.band t).carrier := by
  unfold right
  rw [spatialImage_pre_iso,spatialImage_pre_iso,image_sub]

theorem image_cutBoundary : spatialImage c.cutBoundary = c.chart.imageSet (translations.cutSlice t).carrier := by
  unfold cutBoundary
  rw [spatialImage_pre_iso,spatialImage_pre_iso,image_sub]

theorem compact_band [CompactSpace SpatialFactor] : IsCompact (c.chart.imageSet (translations.band
    t).carrier) := by
  rw [← c.image_right]
  exact spatialImage_compact (translations.compact_cylinderRegion t) _

theorem away_cutBoundary : Disjoint U (spatialImage (X := c.core) c.cutBoundary) := by
  rw [c.image_cutBoundary]
  exact c.away.mono_right (c.chart.imageSet_mono (translations.cut_sub c.pos))

theorem pushout [CompactSpace SpatialFactor] : IsPushout c.cutBoundary (translations.start c.pos) c.left
    c.right := by
  apply germGluingSquare_of_images c.agree_on_cut translations.compact_zeroSlice c.compact
    (translations.compact_cylinderRegion t)
    (sub_injective _) c.right_injective c.cutBoundary_injective
  · rw [c.image_left,c.image_right]
    exact c.cover
  · rw [c.image_left,c.image_right,c.meet,← c.image_cutBoundary]
    unfold cutBoundary left
    rw [Category.assoc,Category.assoc,sub_comp,spatialImage_pre_iso,spatialImage_pre_iso,
      spatialImage_pre_iso,spatialImage_pre_iso,image_sub,image_sub]

end Cut
end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep

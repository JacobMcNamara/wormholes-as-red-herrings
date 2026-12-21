module

public import Wormholes.SourceShortCut
public import Wormholes.SourceGermFamilyMap

/-!
# The two copies of the slice at the cut

Identify the two copies by translation through −t. Gluing back
the short cylinder C_B(t) recovers the original germ, including
the identification of 𝓧-structures, by the local action law.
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

namespace Cut
variable (m : translations.Cut X U V t)

abbrev core : sources.GermRep := onSet X.ambient m.coreSet

theorem core_sub : m.coreSet ⊆ X.carrier := subset_union_left.trans m.cover.ge

theorem band_sub : m.chart.imageSet (translations.band t).carrier ⊆ X.carrier :=
  subset_union_right.trans m.cover.ge

theorem cutBoundary_sub : m.chart.imageSet (translations.face t).carrier ⊆ m.coreSet :=
  m.meet.ge.trans inter_subset_left

theorem cutBoundary_inside : (translations.face t).carrier ⊆ m.chart.dom := m.short.face_in.trans m.inside

def left : germOf m.core ⟶ germOf X := sub X.ambient m.core_sub

theorem image_sub {N : sources.XManifold} {K L : Set N.base.space} (h : K ⊆ L) :
    spatialImage (sub N h) = K := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    dsimp only
    rw [point_sub]
    exact z.property
  · exact fun hx => ⟨⟨x,hx⟩,point_sub h _⟩

theorem iso_pre {F Y Z : sources.GermRep} (e : germOf F ≅ germOf Y) {f : germOf Y ⟶ germOf Z}
    (hf : Function.Injective (point f)) : Function.Injective (point (e.hom ≫ f)) := by
  intro x y h
  rw [point_comp e.hom,point_comp e.hom] at h
  exact (homeomorph e).injective (hf h)

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

def cutBoundary : germOf translations.zeroSlice ⟶ germOf m.core :=
  (faceIso m.short).inv ≫ (m.chart.imageIso m.inj m.cutBoundary_inside).hom ≫ sub X.ambient m.cutBoundary_sub

def right : germOf (translations.cylinderRegion t) ⟶ germOf X :=
  (bandIso m.short).inv ≫ (m.chart.imageIso m.inj m.inside).hom ≫ sub X.ambient m.band_sub

theorem agree_on_cut : m.cutBoundary ≫ m.left = start m.short ≫ m.right := by
  unfold cutBoundary left right
  rw [← Category.assoc (start _),start_band,← face_in_band,Category.assoc,Category.assoc,
    Category.assoc,← m.chart.imageIso_sub_assoc]
  erw [sub_comp,sub_comp]

theorem finish_right : finish m.short ≫ m.right = m.chart.germ := by
  unfold right
  rw [← Category.assoc,finish_band,← m.chart.imageIso_sub_assoc]
  erw [sub_comp,m.chart.imageIso_germ]

theorem earlier_future (h : translations.Short t) :
    CarriesSide (faceIso h).inv (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).future)
      {x | -t < (timeCoordinate.coord x).1} := by
  let p := translations.translationChart h.to_face
  refine ⟨_,translations.zeroSlice.incl p.dom,translations.zeroSlice.incl_shrink _ p.covers,p.leg,p.incl_germ,?_⟩
  intro x
  change -t < (timeCoordinate.coord ((translations.translateOnOverlap (-t)).base x)).1 ↔
    0 < (timeCoordinate.coord x.val).1
  erw [translations.coord (-t) x]
  simp [Spacetime.TimeCoordinate.translate]

theorem omits : OmitsSide m.cutBoundary (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).future) := by
  apply OmitsSide.pre _ (earlier_future m.short)
  let D := translations.face t
  let p := m.chart.imageChart m.cutBoundary_inside
  apply OmitsSide.of_eventually (D.incl m.chart.dom) (D.incl_shrink m.chart.dom m.cutBoundary_inside)
    (p.leg ≫ enlarge X.ambient m.cutBoundary_sub)
  · erw [← Category.assoc,p.incl_germ,CategoryTheory.Functor.map_comp]
    rfl
  · intro z hz
    filter_upwards [m.local_side z hz] with w hw
    exact hw.trans not_lt.symm

theorem cutBoundary_injective : Function.Injective (point m.cutBoundary) :=
  iso_pre (faceIso m.short).symm (iso_pre _ (sub_injective _))

theorem right_injective : Function.Injective (point m.right) :=
  iso_pre (bandIso m.short).symm (iso_pre _ (sub_injective _))

theorem image_right : spatialImage m.right = m.chart.imageSet (translations.band t).carrier := by
  change spatialImage ((bandIso m.short).symm.hom ≫ _ ≫ _) = _
  rw [spatialImage_pre_iso,spatialImage_pre_iso,image_sub]

theorem image_cutBoundary : spatialImage m.cutBoundary = m.chart.imageSet (translations.face t).carrier := by
  change spatialImage ((faceIso m.short).symm.hom ≫ _ ≫ _) = _
  rw [spatialImage_pre_iso,spatialImage_pre_iso,image_sub]

end Cut
end LocalTimeTranslations
end Wormholes.Source.SmoothStack

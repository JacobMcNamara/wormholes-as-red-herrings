module

public import Wormholes.SourceShortTimeCylinderModel
public import Wormholes.SourceTimeLiftsCompare
public import Wormholes.SourceLocalIndependence

/-!
# Restricting the time interval without changing the identification at zero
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

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel
universe b
variable {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}


namespace ShortTimeCylinderModel
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] (shortTimeModel :
  ShortTimeCylinderModel sliceFunctor B SpatialFactor)
  {δ r s : ℝ} (translationLifts : TimeTranslationLifts (sources := sources) shortTimeModel.timeCoordinate
    shortTimeModel.ambient shortTimeModel.modelInclusion shortTimeModel.hi δ)
  (hr : 0 < r) (hε : r+r ≤ shortTimeModel.ε) (hs : 0 < s) (hδ : s+s ≤ δ)
  (p : r ≤ s) (k : shortTimeModel.translationLifts.Agree translationLifts r)

def withLifts : ShortTimeCylinderModel sliceFunctor B SpatialFactor :=
  { shortTimeModel with ε := δ, translationLifts := translationLifts }

def inclusion (p : r ≤ s) (k : shortTimeModel.translationLifts.Agree translationLifts r) :
    (shortTimeModel.cylinderModel hr hε).Inclusion ((shortTimeModel.withLifts translationLifts).cylinderModel
      hs hδ) where
  modelMap := 𝟙 _
  injective := Function.injective_id
  time _ := rfl
  comm _ := (Category.comp_id _).trans (Category.id_comp _).symm
  ambientMap := withinOpen shortTimeModel.ambient (TimeTranslationLifts.band_mono shortTimeModel.timeCoordinate
    shortTimeModel.modelInclusion p)
  base := by
    have eq := congrArg (fun f : part shortTimeModel.ambient (shortTimeModel.timeCoordinate.band
      shortTimeModel.modelInclusion r) ⟶ shortTimeModel.ambient => f.base)
      (withinOpen_enter (M := shortTimeModel.ambient)
        (TimeTranslationLifts.band_mono shortTimeModel.timeCoordinate shortTimeModel.modelInclusion p))
    exact congrArg (fun f => f ≫ shortTimeModel.modelInclusion) eq
  intertwinesTranslations u := shortTimeModel.translationLifts.band_compare translationLifts k p hδ u

theorem inclusion_zeroSlice :
    (shortTimeModel.inclusion translationLifts hr hε hs hδ p k).zeroSlice ≫
      ((shortTimeModel.withLifts translationLifts).smallerIso hs).hom =
      (shortTimeModel.smallerIso hr).hom := by
  let j := shortTimeModel.inclusion translationLifts hr hε hs hδ p k
  change (germs sources).map j.zeroSliceArrow ≫ (germs sources).map ((shortTimeModel.withLifts
    translationLifts).smaller s) =
    (germs sources).map (shortTimeModel.smaller r)
  erw [← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (withinOpen_enter (M := shortTimeModel.ambient)
    (TimeTranslationLifts.band_mono shortTimeModel.timeCoordinate shortTimeModel.modelInclusion p)))

theorem inclusion_origin :
    post (componentGerm) (shortTimeModel.cylinderModel hr hε).origin (shortTimeModel.inclusion translationLifts
      hr hε hs hδ p k).zeroSlice =
      ((shortTimeModel.withLifts translationLifts).cylinderModel hs hδ).origin := by
  funext x
  apply (cancel_mono ((shortTimeModel.withLifts translationLifts).smallerIso hs).hom).mp
  unfold post
  erw [Category.assoc,shortTimeModel.inclusion_zeroSlice translationLifts hr hε hs hδ p k]
  exact (congrFun (shortTimeModel.cylinderModel_origin hr hε) x).trans
    (congrFun ((shortTimeModel.withLifts translationLifts).cylinderModel_origin hs hδ) x).symm

variable {forgetArrow : ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  [CompactSpace SpatialFactor] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {t : ℝ}

include p k in
theorem cylinder_le (ht : 0 < t) :
    (shortTimeModel.cylinderModel hr hε).extend.cylinder o ht =
      ((shortTimeModel.withLifts translationLifts).cylinderModel hs hδ).extend.cylinder o ht :=
  (shortTimeModel.cylinderModel hr hε).cylinder_eq _ (shortTimeModel.inclusion translationLifts hr hε hs hδ p k) o
    (shortTimeModel.inclusion_origin translationLifts hr hε hs hδ p k) ht

/-- The cylinder only depends on the 𝓧-preserving local diffeomorphisms
between neighborhoods of points in an arbitrarily small band, even when
the cylinder parameter exceeds both step bounds. -/
theorem cylinder_germ (ha : ∃ a : ℝ, 0 < a ∧ shortTimeModel.translationLifts.Agree translationLifts a)
    (ht : 0 < t) :
    (shortTimeModel.cylinderModel hr hε).extend.cylinder o ht =
      ((shortTimeModel.withLifts translationLifts).cylinderModel hs hδ).extend.cylinder o ht := by
  obtain ⟨a,ha,he⟩ := ha
  let u := min a (min r s)
  have hu : 0 < u := lt_min ha (lt_min hr hs)
  have ur : u ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have us : u ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hε' : u + u ≤ shortTimeModel.ε := (add_le_add ur ur).trans hε
  have l := shortTimeModel.cylinder_le shortTimeModel.translationLifts hu hε' hr hε ur
    (shortTimeModel.translationLifts.agree_refl u) o ht
  have m := shortTimeModel.cylinder_le translationLifts hu hε' hs hδ us
    (shortTimeModel.translationLifts.agree_mono translationLifts he (min_le_left _ _)) o ht
  exact l.symm.trans m

theorem cylinder_radius (hε' : s+s ≤ shortTimeModel.ε) (ht : 0 < t) :
    (shortTimeModel.cylinderModel hr hε).extend.cylinder o ht =
      (shortTimeModel.cylinderModel hs hε').extend.cylinder o ht :=
  shortTimeModel.cylinder_germ shortTimeModel.translationLifts hr hε hs hε' o
    ⟨r,hr,shortTimeModel.translationLifts.agree_refl r⟩ ht

end ShortTimeCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

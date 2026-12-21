module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermBarPoints

/-!
# Conjugation of products with time translations

Conjugate the 𝓧-structure and all of its translation maps over the same
product coordinates. Each cylinder region and both of its end maps are then
the conjugates of the corresponding original ones.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (translations : TimeTranslationsOnProduct sources SpatialFactor) (conjugation : sources.Conjugation)

theorem bar_timeTranslation_base (t : ℝ) (x : (conjugation.bar.obj translations.ambient).base.space) :
    conjugation.baseHomeo translations.zeroSlice ((conjugation.bar.map (translations.timeTranslation t)).base
      x) =
      (translations.timeTranslation t).base (conjugation.baseHomeo translations.zeroSlice x) :=
  conjugation.bar_base (X := onSet translations.ambient univ) (Y := onSet translations.ambient univ)
    ⟨translations.timeTranslation t, fun _ _ => mem_univ _⟩ x

def bar : TimeTranslationsOnProduct sources SpatialFactor where
  ambient := conjugation.bar.obj translations.ambient
  coordinates := (conjugation.baseHomeo translations.zeroSlice).trans translations.coordinates
  timeTranslation t := conjugation.bar.map (translations.timeTranslation t)
  coord t x := (congrArg translations.coordinates (translations.bar_timeTranslation_base conjugation t
    x)).trans (translations.coord t _)
  zero := by rw [translations.zero, conjugation.bar.map_id]
  comp s t := by rw [← conjugation.bar.map_comp, translations.comp]

theorem bar_coord (x : (conjugation.bar.obj translations.ambient).base.space) :
    (translations.bar conjugation).coordinates x = translations.coordinates ((eqToHom (conjugation.base
      translations.ambient)).toFun x) := rfl

theorem bar_timeTranslation (t : ℝ) : (translations.bar conjugation).timeTranslation t = conjugation.bar.map
    (translations.timeTranslation t) := rfl

theorem bar_zeroSlice : (translations.bar conjugation).zeroSlice =
    conjugation.barGermRep.obj translations.zeroSlice := rfl

theorem bar_cylinderRegion (t : ℝ) : (translations.bar conjugation).cylinderRegion t =
    conjugation.barGermRep.obj (translations.cylinderRegion t) := rfl

variable {t : ℝ} (ht : 0 < t)

theorem bar_incomingInclusion :
    (translations.bar conjugation).incomingInclusion ht = conjugation.barGermRep.map
      (translations.incomingInclusion ht) :=
  hom_ext (conjugation.bar.map_id translations.ambient).symm

theorem bar_outgoingInclusion :
    (translations.bar conjugation).outgoingInclusion ht = conjugation.barGermRep.map
      (translations.outgoingInclusion ht) := rfl

theorem bar_start : (translations.bar conjugation).start ht = conjugation.germBar.map (translations.start
    ht) := by
  unfold start
  erw [conjugation.germBar_map, translations.bar_incomingInclusion]
  rfl

theorem bar_finish : (translations.bar conjugation).finish ht = conjugation.germBar.map (translations.finish
    ht) :=
  (conjugation.germBar_map (translations.outgoingInclusion ht)).symm

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermBar

/-!
# Reflection of a cylinder (§3.2.1)

The chosen 𝓧-isomorphism to the conjugate acts by (s, x) ↦ (−s, x)
and intertwines translation by t with translation by −t. Composing
translation by −t with this reflection gives (s, x) ↦ (t − s, x),
exchanging the boundary components of [0,t] × B. The square of the
reflection does not enter this argument.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

local notation "germOf" => Functor.obj (germs sources)

structure Reflect (translations : TimeTranslationsOnProduct sources SpatialFactor) (conjugation :
    sources.Conjugation) where
  reflection : translations.ambient ≅ conjugation.bar.obj translations.ambient
  coord : ∀ x, translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
    (reflection.hom.base x)) =
    (-(translations.coordinates x).1, (translations.coordinates x).2)
  intertwine : ∀ t, translations.timeTranslation t ≫ reflection.hom = reflection.hom ≫ conjugation.bar.map
    (translations.timeTranslation (-t))

def timeTranslationIso (translations : TimeTranslationsOnProduct sources SpatialFactor) (t : ℝ) :
    translations.ambient ≅ translations.ambient where
  hom := translations.timeTranslation t
  inv := translations.timeTranslation (-t)
  hom_inv_id := by rw [translations.comp, neg_add_cancel, translations.zero]
  inv_hom_id := by rw [translations.comp, add_neg_cancel, translations.zero]

namespace Reflect

variable {translations : TimeTranslationsOnProduct sources SpatialFactor} {conjugation : sources.Conjugation}
  (j : translations.Reflect conjugation) {t : ℝ}

def restrictIso {X Y : sources.GermRep} (e : X.ambient ≅ Y.ambient)
    (he : ∀ x, e.hom.base x ∈ Y.carrier ↔ x ∈ X.carrier) : X ≅ Y where
  hom := ⟨e.hom, fun x => (he x).mpr⟩
  inv := ⟨e.inv, by
    intro y hy
    apply (he _).mp
    change (e.inv ≫ e.hom).base y ∈ Y.carrier
    rw [e.inv_hom_id]
    exact hy⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

def zeroSliceIso : translations.zeroSlice ≅ conjugation.barGermRep.obj translations.zeroSlice :=
  restrictIso j.reflection (by
    intro x
    change (translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
      (j.reflection.hom.base x))).1 = 0 ↔ (translations.coordinates x).1 = 0
    rw [j.coord]
    exact neg_eq_zero)

theorem cylinderRegion_coord (t : ℝ) (x : translations.ambient.base.space) :
    translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
      ((translations.timeTranslation (-t) ≫ j.reflection.hom).base x)) =
      (t - (translations.coordinates x).1, (translations.coordinates x).2) := by
  change translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
    (j.reflection.hom.base ((translations.timeTranslation (-t)).base x))) = _
  rw [j.coord, translations.coord]
  simp only [neg_add, neg_neg, sub_eq_add_neg]

def cylinderRegionIso (t : ℝ) : translations.cylinderRegion t ≅ conjugation.barGermRep.obj
    (translations.cylinderRegion t) :=
  restrictIso (translations.timeTranslationIso (-t) ≪≫ j.reflection) (by
    intro x
    change (translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
      ((translations.timeTranslation (-t) ≫ j.reflection.hom).base x))).1
      ∈ Icc 0 t ↔ (translations.coordinates x).1 ∈ Icc 0 t
    rw [j.cylinderRegion_coord]
    change (0 ≤ t - (translations.coordinates x).1 ∧ t - (translations.coordinates x).1 ≤ t) ↔ (0 ≤
      (translations.coordinates x).1 ∧ (translations.coordinates x).1 ≤ t)
    rw [sub_nonneg, sub_le_self_iff, and_comm])

def zeroSlice : germOf translations.zeroSlice ≅ conjugation.germBar.obj (germOf translations.zeroSlice) :=
  (germs sources).mapIso j.zeroSliceIso

def cylinderRegion (t : ℝ) : germOf (translations.cylinderRegion t) ≅ conjugation.germBar.obj (germOf
    (translations.cylinderRegion t)) :=
  (germs sources).mapIso (j.cylinderRegionIso t)

theorem start (ht : 0 < t) :
    translations.start ht ≫ (j.cylinderRegion t).hom = j.zeroSlice.hom ≫ conjugation.germBar.map
      (translations.finish ht) := by
  unfold TimeTranslationsOnProduct.finish
  rw [conjugation.germBar_map]
  change (germs sources).map (translations.incomingInclusion ht) ≫
    (germs sources).map (j.cylinderRegionIso t).hom =
    (germs sources).map j.zeroSliceIso.hom ≫ (germs sources).map (conjugation.barGermRep.map
      (translations.outgoingInclusion ht))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  change 𝟙 translations.ambient ≫ translations.timeTranslation (-t) ≫ j.reflection.hom = j.reflection.hom ≫
    conjugation.bar.map (translations.timeTranslation t)
  rw [Category.id_comp, j.intertwine, neg_neg]

theorem finish (ht : 0 < t) :
    translations.finish ht ≫ (j.cylinderRegion t).hom = j.zeroSlice.hom ≫ conjugation.germBar.map
      (translations.start ht) := by
  unfold TimeTranslationsOnProduct.start
  rw [conjugation.germBar_map]
  change (germs sources).map (translations.outgoingInclusion ht) ≫
    (germs sources).map (j.cylinderRegionIso t).hom =
    (germs sources).map j.zeroSliceIso.hom ≫ (germs sources).map (conjugation.barGermRep.map
      (translations.incomingInclusion ht))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  change translations.timeTranslation t ≫ translations.timeTranslation (-t) ≫ j.reflection.hom =
    j.reflection.hom ≫ conjugation.bar.map (𝟙 translations.ambient)
  rw [← Category.assoc, translations.comp, neg_add_cancel, translations.zero, Category.id_comp,
    conjugation.bar.map_id, Category.comp_id]

end Reflect

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

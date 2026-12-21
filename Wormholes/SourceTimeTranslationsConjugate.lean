module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermBar

/-!
# Conjugating the ends of an 𝓧-cylinder

An isomorphism of the ambient 𝓧-manifolds over the same time coordinate
restricts to the initial slice and to each cylinder region. Intertwining the
time translations of the 𝓧-structure identifies the terminal boundary identifications as well.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set

universe u v h v' u' b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

/-- An 𝓧-isomorphism to the conjugate product with time translations, including the
identification of the 𝓧-structures over the translations. -/
structure Conjugate (translations' : TimeTranslationsOnProduct sources P') (translations :
    TimeTranslationsOnProduct sources SpatialFactor) (conjugation : sources.Conjugation) where
  conjugateIso : translations'.ambient ≅ conjugation.bar.obj translations.ambient
  time : ∀ x, (translations.coordinates ((eqToHom (conjugation.base translations.ambient))
    (conjugateIso.hom.base x))).1 = (translations'.coordinates x).1
  intertwinesTranslations : ∀ t, translations'.timeTranslation t ≫ conjugateIso.hom = conjugateIso.hom ≫
    conjugation.bar.map (translations.timeTranslation t)

namespace Conjugate

variable {translations' : TimeTranslationsOnProduct sources P'} {translations :
  TimeTranslationsOnProduct sources SpatialFactor} {conjugation : sources.Conjugation}
  (j : translations'.Conjugate translations conjugation) {t : ℝ}

def onSubset (U : Set translations'.ambient.base.space) (V : Set translations.ambient.base.space)
    (h : ∀ x, (eqToHom (conjugation.base translations.ambient)) (j.conjugateIso.hom.base x) ∈ V ↔ x ∈ U) :
    onSet translations'.ambient U ≅ conjugation.barGermRep.obj (onSet translations.ambient V) where
  hom := ⟨j.conjugateIso.hom, fun x hx => (h x).mpr hx⟩
  inv := ⟨j.conjugateIso.inv, by
    intro y hy
    have e : j.conjugateIso.hom.base (j.conjugateIso.inv.base y) = y :=
      congrArg (fun f : conjugation.bar.obj translations.ambient ⟶ conjugation.bar.obj translations.ambient =>
        f.base y) j.conjugateIso.inv_hom_id
    apply (h _).mp
    rw [e]
    exact hy⟩
  hom_inv_id := hom_ext j.conjugateIso.hom_inv_id
  inv_hom_id := hom_ext j.conjugateIso.inv_hom_id

def zeroSliceIso : translations'.zeroSlice ≅ conjugation.barGermRep.obj translations.zeroSlice :=
  j.onSubset translations'.zeroSlice.carrier translations.zeroSlice.carrier fun x => by
    change (translations.coordinates ((eqToHom (conjugation.base translations.ambient))
      (j.conjugateIso.hom.base x))).1 = 0 ↔ (translations'.coordinates x).1 = 0
    rw [j.time]

def cylinderRegionIso (t : ℝ) : translations'.cylinderRegion t ≅ conjugation.barGermRep.obj
    (translations.cylinderRegion t) :=
  j.onSubset (translations'.cylinderRegion t).carrier (translations.cylinderRegion t).carrier fun x => by
    change (translations.coordinates ((eqToHom (conjugation.base translations.ambient))
      (j.conjugateIso.hom.base x))).1 ∈ Icc 0 t ↔ (translations'.coordinates x).1 ∈ Icc 0 t
    rw [j.time]

theorem zeroSliceIso_arrow : j.zeroSliceIso.hom.arrow = j.conjugateIso.hom := rfl

theorem cylinderRegionIso_arrow (t : ℝ) : (j.cylinderRegionIso t).hom.arrow = j.conjugateIso.hom := rfl

def zeroSlice : germOf translations'.zeroSlice ≅ conjugation.germBar.obj (germOf translations.zeroSlice) :=
    (germFunctor).mapIso j.zeroSliceIso

def cylinderRegion (t : ℝ) : germOf (translations'.cylinderRegion t) ≅ conjugation.germBar.obj (germOf
    (translations.cylinderRegion t)) :=
  (germFunctor).mapIso (j.cylinderRegionIso t)

@[reassoc] theorem start (ht : 0 < t) :
    translations'.start ht ≫ (j.cylinderRegion t).hom = j.zeroSlice.hom ≫ conjugation.germBar.map
      (translations.start ht) := by
  have h : translations'.incomingInclusion ht ≫ (j.cylinderRegionIso t).hom =
      j.zeroSliceIso.hom ≫ conjugation.barGermRep.map (translations.incomingInclusion ht) := by
    apply hom_ext
    change 𝟙 translations'.ambient ≫ j.conjugateIso.hom = j.conjugateIso.hom ≫ conjugation.bar.map
      (𝟙 translations.ambient)
    rw [conjugation.bar.map_id, Category.id_comp, Category.comp_id]
  unfold TimeTranslationsOnProduct.start
  erw [conjugation.germBar_map]
  exact ((germFunctor).map_comp _ _).symm.trans (((germFunctor).congr_map h).trans ((germFunctor).map_comp _ _))

@[reassoc] theorem finish (ht : 0 < t) :
    translations'.finish ht ≫ (j.cylinderRegion t).hom = j.zeroSlice.hom ≫ conjugation.germBar.map
      (translations.finish ht) := by
  have h : translations'.outgoingInclusion ht ≫ (j.cylinderRegionIso t).hom =
      j.zeroSliceIso.hom ≫ conjugation.barGermRep.map (translations.outgoingInclusion ht) :=
    hom_ext (j.intertwinesTranslations t)
  unfold TimeTranslationsOnProduct.finish
  erw [conjugation.germBar_map]
  exact ((germFunctor).map_comp _ _).symm.trans (((germFunctor).congr_map h).trans ((germFunctor).map_comp _ _))

end Conjugate

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

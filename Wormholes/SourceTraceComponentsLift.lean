module

public import Wormholes.SourceTimeTranslationsConjugate
public import Wormholes.SourceTimeTranslationsFixed

/-!
# Composing the reflections for B and B̄

Here the time translations are defined on a product with time translations.
Identify the product for B̄ with the conjugate of that for B by `c`.
Reflect first at B, then at B̄. The composite commutes with time
translations and fixes every point of ℝ × B. Its action on the
𝓧-structure can be nontrivial. In `SourceTraceComponentsDeck` we
identify its restriction to the germ of spacetime at time zero
with the twist θ_B.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory GermRep

universe u v h v' u' b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

local notation "germOf" => Functor.obj (germs sources)

/-- The identification of a germ with its double conjugate
induces the expected map on points. -/
theorem Conjugation.square_point (conjugation : sources.Conjugation) (X : sources.GermRep)
    (x : (conjugation.barGermRep.obj (conjugation.barGermRep.obj X)).carrier) :
    point (X := conjugation.barGermRep.obj (conjugation.barGermRep.obj X)) (Y := X)
      (eqToHom (Functor.congr_obj conjugation.germBar_square (germOf X))) x =
      conjugation.subsetHomeo X (conjugation.subsetHomeo (conjugation.barGermRep.obj X) x) := by
  have h : eqToHom (Functor.congr_obj conjugation.germBar_square (germOf X)) =
      (germs sources).map (eqToHom (conjugation.barGermRep_obj_square X)) := by
    rw [eqToHom_map]
    rfl
  apply Subtype.ext
  erw [h, point_map_val, eqToHom_arrow]
  change ((Pseudofunctor.CoGrothendieck.forget sources.value).map (eqToHom _)).toFun x.val =
    (eqToHom (conjugation.base (conjugation.bar.obj X.ambient)) ≫ eqToHom (conjugation.base X.ambient)).toFun
      x.val
  rw [eqToHom_map, eqToHom_trans]
  rfl

namespace GermRep.TimeTranslationsOnProduct

variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {P' : Type b'} [TopologicalSpace P']
    {translations : TimeTranslationsOnProduct sources SpatialFactor} {translations' :
      TimeTranslationsOnProduct sources P'} {conjugation : sources.Conjugation}
    (j : translations.Reflect conjugation) (j' : translations'.Reflect conjugation)
      (c : translations'.Conjugate translations conjugation)

/-- Apply the reflection on the product for B and then the one for B̄, with the prescribed double conjugation identification. -/
def Reflect.reflectTwice : translations.ambient ≅ translations.ambient :=
  j.reflection ≪≫ c.conjugateIso.symm ≪≫ j'.reflection ≪≫ conjugation.bar.mapIso c.conjugateIso ≪≫ eqToIso
    (Functor.congr_obj conjugation.square translations.ambient)

def Reflect.reflectTwiceOnSlice : translations.zeroSlice ≅ translations.zeroSlice :=
  j.zeroSliceIso ≪≫ c.zeroSliceIso.symm ≪≫ j'.zeroSliceIso ≪≫ conjugation.barGermRep.mapIso c.zeroSliceIso ≪≫
    eqToIso (conjugation.barGermRep_obj_square translations.zeroSlice)

theorem Reflect.reflectTwiceOnSlice_arrow :
    (j.reflectTwiceOnSlice j' c).hom.arrow = (j.reflectTwice j' c).hom := by
  unfold reflectTwiceOnSlice reflectTwice
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom,
    comp_arrow, conjugation.barGermRep_arrow, eqToHom_arrow]
  rfl

theorem Reflect.reflectTwiceOnSlice_map :
    (germs sources).map (j.reflectTwiceOnSlice j' c).hom =
      j.zeroSlice.hom ≫ c.zeroSlice.inv ≫ j'.zeroSlice.hom ≫ conjugation.germBar.map c.zeroSlice.hom ≫
        eqToHom (Functor.congr_obj conjugation.germBar_square (germOf translations.zeroSlice)) := by
  unfold reflectTwiceOnSlice zeroSlice Conjugate.zeroSlice
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso.hom, Functor.map_comp, eqToHom_map]
  rfl

theorem Reflect.reflectTwiceOnSlice_fixed (x : translations.zeroSlice.carrier) :
    point ((germs sources).map (j.reflectTwiceOnSlice j' c).hom) x = x := by
  rw [j.reflectTwiceOnSlice_map]
  erw [point_comp, point_comp, point_comp, point_comp, conjugation.square_point,
    conjugation.bar_point c.zeroSlice.hom, j'.fixes, ← point_comp, c.zeroSlice.inv_hom_id, point_id, j.fixes]

theorem Reflect.reflectTwice_commutes (t : ℝ) :
    translations.timeTranslation t ≫ (j.reflectTwice j' c).hom = (j.reflectTwice j' c).hom ≫
      translations.timeTranslation t := by
  have hc : conjugation.bar.map (translations.timeTranslation (-t)) ≫ c.conjugateIso.inv = c.conjugateIso.inv ≫
    translations'.timeTranslation (-t) := by
    apply (cancel_mono c.conjugateIso.hom).mp
    rw [Category.assoc, c.conjugateIso.inv_hom_id, Category.comp_id, Category.assoc,
      c.intertwinesTranslations, c.conjugateIso.inv_hom_id_assoc]
  have he : conjugation.bar.map (conjugation.bar.map (translations.timeTranslation t)) ≫
    eqToHom (Functor.congr_obj conjugation.square translations.ambient) =
      eqToHom (Functor.congr_obj conjugation.square translations.ambient) ≫ translations.timeTranslation t := by
    simpa only [eqToHom_app, Functor.comp_map, Functor.id_map] using
      (eqToHom conjugation.square).naturality (translations.timeTranslation t)
  unfold reflectTwice
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc, j.intertwine, Category.assoc, ← Category.assoc (conjugation.bar.map _), hc,
    Category.assoc, ← Category.assoc (translations'.timeTranslation _), j'.intertwine, neg_neg, Category.assoc,
    ← Category.assoc (conjugation.bar.map _), ← conjugation.bar.map_comp, c.intertwinesTranslations,
      conjugation.bar.map_comp,
    Category.assoc, he]

theorem Reflect.reflectTwice_fixed (x : translations.ambient.base.space) :
    (j.reflectTwice j' c).hom.base x = x := by
  let z := translations.coordinates.symm (0, (translations.coordinates x).2)
  have hz : translations.coordinates z = (0, (translations.coordinates x).2) :=
    translations.coordinates.apply_symm_apply _
  let y : translations.zeroSlice.carrier := ⟨z, congrArg Prod.fst hz⟩
  have h₀ : (j.reflectTwice j' c).hom.base z = z := by
    have q := congrArg Subtype.val (j.reflectTwiceOnSlice_fixed j' c y)
    rw [point_map_val, j.reflectTwiceOnSlice_arrow] at q
    exact q
  let t := (translations.coordinates x).1
  have hx : (translations.timeTranslation t).base z = x := by
    apply translations.coordinates.injective
    rw [translations.coord, hz, add_zero]
  have eq : (j.reflectTwice j' c).hom.base ((translations.timeTranslation t).base z) =
      (translations.timeTranslation t).base ((j.reflectTwice j' c).hom.base z) :=
    congrArg (fun f : translations.ambient ⟶ translations.ambient => f.base z) (j.reflectTwice_commutes j' c t)
  rwa [hx, h₀, hx] at eq

end GermRep.TimeTranslationsOnProduct
end Wormholes.Source.SmoothStack

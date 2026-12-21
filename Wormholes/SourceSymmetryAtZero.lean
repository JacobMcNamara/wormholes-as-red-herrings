module

public import Wormholes.SourceGermSymmetryExtend

/-!
# Recovering a reflection and a bar comparison from germs of spacetime along the slice

Reversing translations and fixing the zero section force the spatial
coordinate of a reflection. This is a pointwise calculation only.
The comparison along the slice on the 𝓧-preserving local diffeomorphisms uses the extension theorem.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial Germ

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation}
  {SpatialFactor : Type b} {Q : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace Q]

local notation "germOf" => Functor.obj (germs sources)

def FixesSubset {X : sources.GermRep} (conjugation : sources.Conjugation) (e : germOf X ⟶
    conjugation.germBar.obj (germOf X)) :
    Prop :=
  ∀ x, conjugation.subsetHomeo X (point (Y := conjugation.barGermRep.obj X) e x) = x

theorem FixesSubset.transport {X Y : sources.GermRep} (a : germOf X ≅ germOf Y)
    {e : germOf X ⟶ conjugation.germBar.obj (germOf X)} {f : germOf Y ⟶ conjugation.germBar.obj (germOf Y)}
    (he : FixesSubset conjugation e) (h : a.hom ≫ f = e ≫ conjugation.germBar.map a.hom) :
    FixesSubset conjugation f := by
  intro y
  obtain ⟨x,hx⟩ := (homeomorph a).surjective y
  erw [← hx,homeomorph_apply,← point_comp a.hom (Z := conjugation.barGermRep.obj Y) f, h,
    point_comp (Y := conjugation.barGermRep.obj X) (Z := conjugation.barGermRep.obj Y)
      e,conjugation.bar_point,he x]

theorem TimeTranslationsOnProduct.reflection_coord (translations : TimeTranslationsOnProduct sources
    SpatialFactor) (conjugation : sources.Conjugation)
    (m : translations.zeroSlice ⟶ conjugation.barGermRep.obj translations.zeroSlice)
    (hf : FixesSubset conjugation ((germs sources).map m))
    (hm : ∀ t, translations.timeTranslation t ≫ m.arrow = m.arrow ≫ conjugation.bar.map
      (translations.timeTranslation (-t)))
    (x : translations.ambient.base.space) :
    translations.coordinates (eqToHom (conjugation.base translations.ambient) (m.arrow.base x)) =
      (-(translations.coordinates x).1,(translations.coordinates x).2) := by
  let y := translations.coordinates.symm (0,(translations.coordinates x).2)
  have hy : translations.coordinates y = (0,(translations.coordinates x).2) :=
    translations.coordinates.apply_symm_apply _
  have hx : (translations.timeTranslation (translations.coordinates x).1).base y = x := by
    apply translations.coordinates.injective
    rw [translations.coord,hy]
    simp
  have h0 : conjugation.baseHomeo translations.zeroSlice (m.arrow.base y) = y := by
    have he := congrArg Subtype.val (hf ⟨y,congrArg Prod.fst hy⟩)
    erw [Conjugation.subsetHomeo_val, point_map_val m] at he
    exact he
  conv => lhs; rw [← hx]
  change translations.coordinates (conjugation.baseHomeo translations.zeroSlice ((translations.timeTranslation
    (translations.coordinates x).1 ≫ m.arrow).base y)) = _
  erw [hm]
  change translations.coordinates (conjugation.baseHomeo translations.zeroSlice ((conjugation.bar.map _).base
    (m.arrow.base y))) = _
  erw [translations.bar_timeTranslation_base conjugation,h0,translations.coord,hy]
  exact Prod.ext (add_zero _) rfl

namespace Bordism.LocalCylinderModel

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor)
    (cylinderModel₂ : LocalCylinderModel sliceFunctor D Q)
  (conjugation : sources.Conjugation)

theorem reflect_of_equivariant (e : germOf cylinderModel₁.zeroSlice ≅ conjugation.germBar.obj
    (germOf cylinderModel₁.zeroSlice))
    (hf : FixesSubset conjugation e.hom)
    (he : cylinderModel₁.translationRelation.EquivariantGerm cylinderModel₁.translationRelation conjugation
      (-(AddMonoidHom.id ℝ))
      (S := cylinderModel₁.zeroSlice.carrier) (T := cylinderModel₁.zeroSlice.carrier) e.hom) :
    ∃ j : cylinderModel₁.extend.translations.Reflect conjugation, cylinderModel₁.zeroSliceIso.hom ≫
      j.zeroSlice.hom =
      e.hom ≫ conjugation.germBar.map cylinderModel₁.zeroSliceIso.hom := by
  obtain ⟨R,m,hr,_,hm,hw⟩ := cylinderModel₁.extend_equivariant cylinderModel₁ conjugation _ e
    (show Function.Bijective (fun t : ℝ => -t) from neg_involutive.bijective) he
  have p : ∀ t, cylinderModel₁.extend.translations.timeTranslation t ≫ m.arrow = m.arrow ≫
    conjugation.bar.map (cylinderModel₁.extend.translations.timeTranslation (-t)) := by
    rw [hr]
    exact hm
  have hc := cylinderModel₁.extend.translations.reflection_coord conjugation m (hf.transport
    cylinderModel₁.zeroSliceIso hw) p
  rw [hr] at hc
  let j : cylinderModel₁.extend.translations.Reflect conjugation := ⟨R,hc,hm⟩
  have hj : j.zeroSliceIso.hom = m := hom_ext hr.symm
  exact ⟨j, (congrArg (fun g => cylinderModel₁.zeroSliceIso.hom ≫ (germs sources).map g) hj).trans hw⟩

theorem conjugate_of_equivariant (e : germOf cylinderModel₁.zeroSlice ≅ conjugation.germBar.obj
    (germOf cylinderModel₂.zeroSlice))
    (he : cylinderModel₁.translationRelation.EquivariantGerm cylinderModel₂.translationRelation conjugation
      (AddMonoidHom.id ℝ)
      (S := cylinderModel₁.zeroSlice.carrier) (T := cylinderModel₂.zeroSlice.carrier) e.hom) :
    ∃ j : cylinderModel₁.extend.translations.Conjugate cylinderModel₂.extend.translations conjugation,
      cylinderModel₁.zeroSliceIso.hom ≫ j.zeroSlice.hom =
      e.hom ≫ conjugation.germBar.map cylinderModel₂.zeroSliceIso.hom := by
  obtain ⟨R,m,hr,ht,hm,hw⟩ := cylinderModel₁.extend_equivariant cylinderModel₂ conjugation _ e
    Function.bijective_id he
  let j : cylinderModel₁.extend.translations.Conjugate cylinderModel₂.extend.translations conjugation :=
    ⟨R,ht,hm⟩
  have hj : j.zeroSliceIso.hom = m := hom_ext hr.symm
  exact ⟨j, (congrArg (fun g => cylinderModel₁.zeroSliceIso.hom ≫ (germs sources).map g) hj).trans hw⟩

end Bordism.LocalCylinderModel
end Wormholes.Source.SmoothStack.GermRep

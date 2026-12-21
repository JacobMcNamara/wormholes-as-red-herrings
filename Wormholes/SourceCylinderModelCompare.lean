module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SourceTimeTranslationsPair
public import Wormholes.SourceTimeTranslationsReflect

/-!
# Comparing two products with time translations

An inclusion respecting the boundary identifications at time zero
covers the entire target slice. By time translation it covers the
whole product. Hence it identifies the two cylinders C_B(β) for
each β > 0, including their boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.CylinderModel

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
  {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']
  (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    CylinderModel sliceFunctor B P')

local notation "germOf" => Functor.obj (germs sources)

theorem origin_cover (x : cylinderModel₁.translations.zeroSlice.carrier) :
    ∃ (i : B.Index) (y : (boundaryComponents sliceFunctor B i).germRep.carrier),
      point (X := (boundaryComponents sliceFunctor B i).germRep) (Y := cylinderModel₁.translations.zeroSlice)
        (cylinderModel₁.origin i) y = x := by
  obtain ⟨z, hz⟩ := (homeomorph cylinderModel₁.zeroSliceIdentification).surjective x
  obtain ⟨i, y, hy⟩ := cylinderModel₁.boundaryUnion.cover z
  refine ⟨i, y, ?_⟩
  unfold origin
  erw [point_comp (cylinderModel₁.boundaryUnion.leg i), hy]
  exact hz

variable (j : cylinderModel₁.translations.Inclusion cylinderModel₂.translations)
  (hj : post (sliceFunctor ⋙ Slice.forget sources boundaryModel) cylinderModel₁.origin j.zeroSlice =
  cylinderModel₂.origin)

include hj in
theorem zeroSlice_surjective : Function.Surjective (point j.zeroSlice) := by
  intro x
  obtain ⟨i, y, hy⟩ := cylinderModel₂.origin_cover x
  rw [← hj] at hy
  unfold post at hy
  erw [point_comp (X := (boundaryComponents sliceFunctor B i).germRep)
    (Y := cylinderModel₁.translations.zeroSlice) (Z := cylinderModel₂.translations.zeroSlice)] at hy
  exact ⟨_, hy⟩

include hj in
theorem app_surjective : Function.Surjective j.app.base.toFun := by
  intro x
  let x₀ := cylinderModel₂.translations.coordinates.symm (0, (cylinderModel₂.translations.coordinates x).2)
  have hx₀ : cylinderModel₂.translations.coordinates x₀ = (0, (cylinderModel₂.translations.coordinates x).2) :=
    cylinderModel₂.translations.coordinates.apply_symm_apply _
  obtain ⟨y, hy⟩ := cylinderModel₁.zeroSlice_surjective cylinderModel₂ j hj ⟨x₀, congrArg Prod.fst hx₀⟩
  have he : j.app.base y.val = x₀ := (j.point_zeroSlice y).symm.trans (congrArg Subtype.val hy)
  refine ⟨(cylinderModel₁.translations.timeTranslation (cylinderModel₂.translations.coordinates x).1).base
    y.val, ?_⟩
  change (cylinderModel₁.translations.timeTranslation (cylinderModel₂.translations.coordinates x).1 ≫
    j.app).base y.val = x
  rw [j.comm]
  apply cylinderModel₂.translations.coordinates.injective
  change cylinderModel₂.translations.coordinates ((cylinderModel₂.translations.timeTranslation
    (cylinderModel₂.translations.coordinates x).1).base (j.app.base y.val)) =
    cylinderModel₂.translations.coordinates x
  rw [he, cylinderModel₂.translations.coord, hx₀, add_zero]

include hj in
theorem app_isIso : IsIso j.app :=
  (isIso_iff_base j.app).mpr
    (Spacetime.isIso_of_bijective _ ⟨j.injective, cylinderModel₁.app_surjective cylinderModel₂ j hj⟩)

def cylinderRegionIso (hj : post (sliceFunctor ⋙ Slice.forget sources boundaryModel) cylinderModel₁.origin
    j.zeroSlice = cylinderModel₂.origin) (t : ℝ) :
    germOf (cylinderModel₁.translations.cylinderRegion t) ≅ germOf (cylinderModel₂.translations.cylinderRegion
      t) := by
  have := cylinderModel₁.app_isIso cylinderModel₂ j hj
  exact (germs sources).mapIso (TimeTranslationsOnProduct.Reflect.restrictIso (asIso j.app)
    (j.cylinderRegion_iff t))

include hj in
theorem cylinderRegionIso_hom (t : ℝ) : (cylinderModel₁.cylinderRegionIso cylinderModel₂ j hj t).hom =
    j.cylinderRegion t := rfl

include hj in
theorem cylinderRegionIso_start {t : ℝ} (ht : 0 < t) :
    cylinderModel₁.translations.start ht ≫ (cylinderModel₁.cylinderRegionIso cylinderModel₂ j hj t).hom =
      j.zeroSlice ≫ cylinderModel₂.translations.start ht :=
  j.start ht

include hj in
theorem cylinderRegionIso_finish {t : ℝ} (ht : 0 < t) :
    cylinderModel₁.translations.finish ht ≫ (cylinderModel₁.cylinderRegionIso cylinderModel₂ j hj t).hom =
      j.zeroSlice ≫ cylinderModel₂.translations.finish ht :=
  j.finish ht

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  [CompactSpace SpatialFactor] [CompactSpace P']

include hj in
theorem cylinder_eq (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {t : ℝ} (ht : 0 < t) :
    cylinderModel₁.cylinder o ht = cylinderModel₂.cylinder o ht := by
  apply (cylinderModel₁.origin_boundary o ht).iso (cylinderModel₂.origin_boundary o ht)
    (cylinderModel₁.cylinderRegionIso cylinderModel₂ j hj t)
  · erw [← post_comp, cylinderModel₁.cylinderRegionIso_start cylinderModel₂ j hj ht, post_comp, hj]
  · erw [← post_comp, cylinderModel₁.cylinderRegionIso_finish cylinderModel₂ j hj ht, post_comp, hj]

end Wormholes.Source.SmoothStack.GermRep.Bordism.CylinderModel

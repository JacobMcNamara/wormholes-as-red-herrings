module

public import Wormholes.SourceGermEquivariance
public import Wormholes.SourceLocalIndependence
public import Wormholes.SourceTimeTranslationsTransport

/-!
# Extending a germ equivariantly on products with time translations

After shrinking the neighborhood on which the representative is
defined, extend it along time translations. Restriction to the slice
at time zero recovers the original germ of the map.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

open CategoryTheory Wormholes.Spatial Germ

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B D : Boundary.{w} Component}
  {SpatialFactor : Type b} {Q : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    LocalCylinderModel sliceFunctor D Q) (conjugation : sources.Conjugation)
  (σ : ℝ →+ ℝ)

local notation "germOf" => Functor.obj (germs sources)

theorem extend_equivariant (e : germOf cylinderModel₁.zeroSlice ≅ conjugation.germBar.obj
    (germOf cylinderModel₂.zeroSlice))
    (hs : Function.Bijective σ)
    (he : cylinderModel₁.translationRelation.EquivariantGerm cylinderModel₂.translationRelation conjugation σ
      (S := cylinderModel₁.zeroSlice.carrier) (T := cylinderModel₂.zeroSlice.carrier) e.hom) :
    ∃ (R : cylinderModel₁.extend.translations.ambient ≅ conjugation.bar.obj
      cylinderModel₂.extend.translations.ambient)
      (m : cylinderModel₁.extend.translations.zeroSlice ⟶
        conjugation.barGermRep.obj cylinderModel₂.extend.translations.zeroSlice),
      m.arrow = R.hom ∧
      (∀ x, (cylinderModel₂.extend.translations.coordinates (eqToHom (conjugation.base
        cylinderModel₂.extend.translations.ambient) (R.hom.base x))).1 =
        σ (cylinderModel₁.extend.translations.coordinates x).1) ∧
      (∀ t, cylinderModel₁.extend.translations.timeTranslation t ≫ R.hom = R.hom ≫ conjugation.bar.map
        (cylinderModel₂.extend.translations.timeTranslation (σ t))) ∧
      cylinderModel₁.zeroSliceIso.hom ≫ (germs sources).map m = e.hom ≫
        conjugation.germBar.map cylinderModel₂.zeroSliceIso.hom := by
  obtain ⟨N,a,ha,h,j,hj⟩ := (cylinderModel₁.equivariantGerm_iff cylinderModel₂ conjugation σ e hs).mp he
  let U := cylinderModel₁.refine a ha h
  let i := cylinderModel₁.refinement a ha h
  have _ : IsIso i.extend.app := U.extend_iso cylinderModel₁ i (cylinderModel₁.refine_origin a ha h)
  let R := (asIso i.extend.app).symm ≪≫ j.iso
  have ht (x : cylinderModel₁.extend.translations.ambient.base.space) :
      (cylinderModel₂.extend.translations.coordinates (eqToHom (conjugation.base
        cylinderModel₂.extend.translations.ambient) (R.hom.base x))).1 =
        σ (cylinderModel₁.extend.translations.coordinates x).1 :=
    let y := i.extend.inverse.app.base x
    (congrArg Prod.fst (j.coord y)).trans
      ((j.time y).trans (congrArg σ (i.extend.inverse.time x)))
  let m : cylinderModel₁.extend.translations.zeroSlice ⟶
    conjugation.barGermRep.obj cylinderModel₂.extend.translations.zeroSlice := {
    arrow := R.hom
    valid := by
      intro x hx
      exact (ht x).trans ((congrArg σ (show (cylinderModel₁.extend.translations.coordinates x).1 =
        0 from hx)).trans
        (map_zero σ)) }
  refine ⟨R,m,rfl,ht,?_,?_⟩
  · intro t
    change cylinderModel₁.extend.translations.timeTranslation t ≫ i.extend.inverse.app ≫ j.globalMap =
      (i.extend.inverse.app ≫ j.globalMap) ≫ _
    erw [← Category.assoc,i.extend.inverse.comm,Category.assoc,j.globalMap_timeTranslation,Category.assoc]
  · have hr : (i.extend.zeroSliceArrow ≫ m).arrow = j.globalMap := by
      change i.extend.app ≫ inv i.extend.app ≫ j.globalMap = _
      exact IsIso.hom_inv_id_assoc _ _
    have hq := j.zeroSlice_extend (i.extend.zeroSliceArrow ≫ m) hr
    have hk : i.zeroSlice ≫ e.hom = j.zeroSlice := hj
    have _ : IsIso i.zeroSlice := (cylinderModel₁.smallerIso a ha h).isIso_hom
    apply (cancel_epi i.zeroSlice).mp
    erw [← Category.assoc,i.zeroSlice_extend,Category.assoc,← Category.assoc i.zeroSlice,hk,hq,
      Functor.map_comp]
    rfl

end Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

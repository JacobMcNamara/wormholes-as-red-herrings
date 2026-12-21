module

public import Wormholes.SourceLocalRecovery
public import Wormholes.SourceConjugation

/-!
# Conjugation of the local time translations

A translation in the conjugate chart is the image of a translation
on a common test object up to isomorphism of its domain. The equivalence given by conjugation identifies this relation with the translation equation
on the conjugate product with time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TranslationRelation

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u' b
section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {SpatialFactor : Type b}
    [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}
  (translations : TranslationRelation (sources := sources) c N i) (conjugation : sources.Conjugation)

def conjugateTranslates (t : ℝ) {Y : sources.XManifold} (a b : Y ⟶ conjugation.bar.obj N) : Prop :=
  ∃ (Z : sources.XManifold) (e : Y ≅ conjugation.bar.obj Z) (u v : Z ⟶ N),
    translations.Translates t u v ∧ a = e.hom ≫ conjugation.bar.map u ∧ b = e.hom ≫ conjugation.bar.map v

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}
  (translations : TranslationRelation (sources := sources) c N i) (conjugation : sources.Conjugation)

theorem conjugateTranslates_iff (h : c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun)
    (hi : Function.Injective i.toFun) (t : ℝ) {Y : sources.XManifold} (a b : Y ⟶ conjugation.bar.obj N) :
    translations.conjugateTranslates conjugation t a b ↔
      a ≫ conjugation.bar.map (translations.leg h 0) ≫ conjugation.bar.map (translations.timeTranslation h t) =
        b ≫ conjugation.bar.map (translations.leg h 0) := by
  constructor
  · rintro ⟨Z,e,u,v,hs,rfl,rfl⟩
    rw [Category.assoc, Category.assoc, ← conjugation.bar.map_comp, ← conjugation.bar.map_comp,
      translations.leg_zero_translates h t u v hs, conjugation.bar.map_comp]
  · intro hab
    let Z := conjugation.bar.obj Y
    let e : Y ≅ conjugation.bar.obj Z := conjugation.reflection.unitIso.app Y
    let _ : conjugation.bar.Full := inferInstanceAs conjugation.reflection.functor.Full
    let _ : conjugation.bar.Faithful := inferInstanceAs conjugation.reflection.functor.Faithful
    let u := conjugation.bar.preimage (e.inv ≫ a)
    let v := conjugation.bar.preimage (e.inv ≫ b)
    have hu : conjugation.bar.map u = e.inv ≫ a := conjugation.bar.map_preimage _
    have hv : conjugation.bar.map v = e.inv ≫ b := conjugation.bar.map_preimage _
    refine ⟨Z,e,u,v,(translations.translates_iff h hi t u v).mpr (conjugation.bar.map_injective ?_),?_,?_⟩
    · rw [conjugation.bar.map_comp,conjugation.bar.map_comp,conjugation.bar.map_comp,hu,hv,
        Category.assoc,Category.assoc,hab]
    · rw [hu,Iso.hom_inv_id_assoc]
    · rw [hv,Iso.hom_inv_id_assoc]

end Wormholes.Source.SmoothStack.TranslationRelation

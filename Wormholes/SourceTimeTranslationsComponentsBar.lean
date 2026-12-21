module

public import Wormholes.SourceTimeTranslationsComponents
public import Wormholes.SourceConjugation

/-!
# Conjugation on a disjoint union of products with time translations

The equivalence defining conjugation carries the universal property of
the components to their conjugates. Thus componentwise isomorphisms
assemble into an ambient isomorphism with the specified action on points.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

open CategoryTheory

universe u v h v' u' b w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {ι : Type w}
  {D E' : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources} {translations₁ translations₂ :
    CompactTimeTranslations.{u,v,h,v',u',b} sources}
  (q : Components D translations₁) (p : Components E' translations₂) (conjugation : sources.Conjugation)

/-- Conjugation preserves the ambient coproduct. -/
theorem bar_universal {Y : sources.XManifold} (g : ∀ i, conjugation.bar.obj (E' i).translations.ambient ⟶ Y) :
    ∃! m : conjugation.bar.obj translations₂.translations.ambient ⟶ Y, ∀ i, conjugation.bar.map (p.leg i).app ≫
      m = g i := by
  let a := conjugation.reflection.toAdjunction
  obtain ⟨m, hm, hu⟩ := p.universal (fun i => a.homEquiv (E' i).translations.ambient Y (g i))
  refine ⟨(a.homEquiv translations₂.translations.ambient Y).symm m, ?_, ?_⟩
  · intro i
    erw [← a.homEquiv_naturality_left_symm, hm, Equiv.symm_apply_apply]
  · intro k hk
    apply (a.homEquiv translations₂.translations.ambient Y).injective
    rw [Equiv.apply_symm_apply]
    apply hu
    intro i
    erw [← a.homEquiv_naturality_left, hk]

variable (f : ∀ i, (D i).translations.ambient ≅ conjugation.bar.obj (E' i).translations.ambient)

/-- Assemble the component isomorphisms into a single isomorphism. -/
def barIso : translations₁.translations.ambient ≅ conjugation.bar.obj translations₂.translations.ambient := by
  let g := fun i => (f i).hom ≫ conjugation.bar.map (p.leg i).app
  have h := p.bar_universal conjugation (fun i => (f i).inv ≫ (q.leg i).app)
  refine ⟨q.desc g, h.choose, ?_, ?_⟩
  · apply q.ext
    intro i
    rw [q.leg_desc_assoc, Category.comp_id]
    unfold g
    rw [Category.assoc, h.choose_spec.1 i, Iso.hom_inv_id_assoc]
  · apply (p.bar_universal conjugation (fun i => conjugation.bar.map (p.leg i).app)).unique
    · intro i
      rw [← Category.assoc, h.choose_spec.1 i, Category.assoc, q.leg_desc]
      unfold g
      rw [Iso.inv_hom_id_assoc]
    · intro i
      exact Category.comp_id _

@[reassoc] theorem leg_barIso (i : ι) :
    (q.leg i).app ≫ (q.barIso p conjugation f).hom = (f i).hom ≫ conjugation.bar.map (p.leg i).app :=
  q.leg_desc (fun j => (f j).hom ≫ conjugation.bar.map (p.leg j).app) i

theorem leg_barIso_point (i : ι) (x : (D i).translations.ambient.base.space) :
    (eqToHom (conjugation.base translations₂.translations.ambient)) ((q.barIso p conjugation f).hom.base
      ((q.leg i).app.base x)) =
      (p.leg i).app.base ((eqToHom (conjugation.base (E' i).translations.ambient)) ((f i).hom.base x)) := by
  have h : (conjugation.bar.map (p.leg i).app).base =
      eqToHom (conjugation.base (E' i).translations.ambient) ≫ (p.leg i).app.base ≫
        eqToHom (conjugation.base translations₂.translations.ambient).symm :=
    Functor.congr_hom conjugation.overBase (p.leg i).app
  change (((q.leg i).app ≫ (q.barIso p conjugation f).hom).base ≫
    eqToHom (conjugation.base translations₂.translations.ambient)).toFun x = _
  rw [q.leg_barIso]
  change (((f i).hom.base ≫ (conjugation.bar.map (p.leg i).app).base) ≫
    eqToHom (conjugation.base translations₂.translations.ambient)).toFun x = _
  rw [h, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  rfl

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

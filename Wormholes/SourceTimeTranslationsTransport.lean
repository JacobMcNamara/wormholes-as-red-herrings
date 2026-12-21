module

public import Wormholes.SourceTimeTranslationsInclusion
public import Wormholes.SourceTimeTranslationsConjugate
public import Wormholes.SourceGermBarPoints

/-!
# Changing the product used for a comparison with bar

A time-preserving inclusion whose ambient map is invertible has an
inverse inclusion. Conjugation comparisons may thus be transported
between products. The formula on slices uses the actual maps of germs.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory

universe u v h v' u' b c d e
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation}
  {SpatialFactor : Type b} {Q : Type c} {S : Type d} {T : Type e}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q] [TopologicalSpace S] [TopologicalSpace T]
  {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₂ :
    TimeTranslationsOnProduct sources Q} {translations₃ : TimeTranslationsOnProduct sources S}
    {translations₄ : TimeTranslationsOnProduct sources T}

namespace Inclusion
variable (j : translations₁.Inclusion translations₂) [IsIso j.app]

theorem inverse_base (x : translations₂.ambient.base.space) : j.app.base ((inv j.app).base x) = x :=
  congrArg (fun f : translations₂.ambient ⟶ translations₂.ambient => f.base x) (IsIso.inv_hom_id j.app)

def inverse : translations₂.Inclusion translations₁ where
  app := inv j.app
  injective := by
    intro x y h
    exact (j.inverse_base x).symm.trans ((congrArg j.app.base.toFun h).trans (j.inverse_base y))
  comm t := by
    apply (cancel_mono j.app).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, j.comm,
      IsIso.inv_hom_id_assoc]
  time x := (j.time ((inv j.app).base x)).symm.trans
    (congrArg (fun y => (translations₂.coordinates y).1) (j.inverse_base x))

theorem zeroSlice_inverse : j.zeroSlice ≫ j.inverse.zeroSlice =
    𝟙 ((germs sources).obj translations₁.zeroSlice) := by
  have e : j.comp j.inverse = refl translations₁ := Inclusion.ext (IsIso.hom_inv_id j.app)
  rw [← comp_zeroSlice, e, refl_zeroSlice]

end Inclusion

namespace Conjugate
variable (c : translations₁.Conjugate translations₂ conjugation) (i : translations₃.Inclusion translations₁)
  (j : translations₂.Inclusion translations₄)
    [IsIso i.app] [IsIso j.app]

def transport : translations₃.Conjugate translations₄ conjugation where
  conjugateIso := asIso i.app ≪≫ c.conjugateIso ≪≫ conjugation.bar.mapIso (asIso j.app)
  time x := by
    have e (y : (conjugation.bar.obj translations₂.ambient).base.space) :
        eqToHom (conjugation.base translations₄.ambient) ((conjugation.bar.map j.app).base y) =
          j.app.base (eqToHom (conjugation.base translations₂.ambient) y) :=
            conjugation.bar_base j.zeroSliceArrow y
    change (translations₄.coordinates (eqToHom (conjugation.base translations₄.ambient)
      ((conjugation.bar.map j.app).base (c.conjugateIso.hom.base (i.app.base x))))).1 = _
    rw [e, j.time, c.time, i.time]
  intertwinesTranslations t := by
    change translations₃.timeTranslation t ≫ i.app ≫ c.conjugateIso.hom ≫ conjugation.bar.map j.app =
      (i.app ≫ c.conjugateIso.hom ≫ conjugation.bar.map j.app) ≫ conjugation.bar.map
        (translations₄.timeTranslation t)
    rw [← Category.assoc, i.comm, Category.assoc, ← Category.assoc (translations₁.timeTranslation t),
      c.intertwinesTranslations, Category.assoc, ← conjugation.bar.map_comp, j.comm, conjugation.bar.map_comp,
      Category.assoc, Category.assoc]

theorem transport_zeroSlice :
    (c.transport i j).zeroSlice.hom = i.zeroSlice ≫ c.zeroSlice.hom ≫ conjugation.germBar.map j.zeroSlice := by
  have e : (c.transport i j).zeroSliceIso.hom =
      i.zeroSliceArrow ≫ c.zeroSliceIso.hom ≫ conjugation.barGermRep.map j.zeroSliceArrow := hom_ext rfl
  change (germs sources).map (c.transport i j).zeroSliceIso.hom = _
  unfold Inclusion.zeroSlice
  erw [e, Functor.map_comp, Functor.map_comp, conjugation.germBar_map]
  rfl

end Conjugate
end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

module

public import Wormholes.SourceTimeChartZero
public import Wormholes.SourceTimeLiftsOnOverlaps
public import Wormholes.SourceLocalBarShift

/-!
# Testing translations along a local conjugating map

It suffices to test one 𝓧-preserving local diffeomorphism on the whole domain of each
partial translation. The test forces equivariance of the underlying
smooth map wherever both endpoints are present.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TranslationRelation

open CategoryTheory Wormholes.Spatial.Germ GermRep

universe u v h v' u' b b'
section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {SpatialFactor : Type b} {Q : Type b'}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  {M M' : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor}
    {c' : M'.ProductTimeCoordinate Q}
  {N N' : sources.XManifold} {i : N.base ⟶ M} {j : N'.base ⟶ M'}
  (translations : TranslationRelation (sources := sources) c N i) (translations' : TranslationRelation
    (sources := sources) c' N' j)
  (conjugation : sources.Conjugation)

theorem conjugateTranslates_base {Y : sources.XManifold} {a b : Y ⟶ conjugation.bar.obj N} {t : ℝ}
    (h : translations.conjugateTranslates conjugation t a b) :
    a.base ≫ eqToHom (conjugation.base N) ≫ i ≫ c.timeTranslation t = b.base ≫ eqToHom (conjugation.base N) ≫
      i := by
  obtain ⟨Z,e,u,v,hs,rfl,rfl⟩ := h
  have hu : (conjugation.bar.map u).base =
      eqToHom (conjugation.base Z) ≫ u.base ≫ eqToHom (conjugation.base N).symm :=
        Functor.congr_hom conjugation.overBase u
  have hv : (conjugation.bar.map v).base =
      eqToHom (conjugation.base Z) ≫ v.base ≫ eqToHom (conjugation.base N).symm :=
        Functor.congr_hom conjugation.overBase v
  change (e.hom.base ≫ (conjugation.bar.map u).base) ≫ _ =
    (e.hom.base ≫ (conjugation.bar.map v).base) ≫ _
  simp only [hu,hv,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,translations.base hs]

variable (σ : ℝ →+ ℝ) (f : N ⟶ conjugation.bar.obj N')

def Preserves : Prop :=
  ∀ {Y : sources.XManifold} {s : ℝ} {a b : Y ⟶ N}, translations.Translates s a b →
    translations'.conjugateTranslates conjugation (σ s) (a ≫ f) (b ≫ f)

variable (hi : Function.Injective i.toFun)

include hi in
theorem equivariantOn (hf : translations.Preserves translations' conjugation σ f) :
    c.EquivariantOn c' i (f.base ≫ eqToHom (conjugation.base N') ≫ j) σ := by
  intro t x y hxy
  let z : c.domain i t := ⟨x, y, hxy.symm⟩
  have hy : (translations.translationLift hi t).base z = y := by
    apply hi
    change ((translations.translationLift hi t).base ≫ i) z = _
    erw [translations.translationLift_base,c.translateOnOverlap_base]
    exact hxy
  have e := translations'.conjugateTranslates_base conjugation (hf (translations.translationLift_translates
    hi t))
  have k := congrArg (fun g : (part N (c.domain i t)).base ⟶ M' => g z) e
  change c'.timeTranslation (σ t) ((f.base ≫ eqToHom (conjugation.base N') ≫ j) x) =
    (f.base ≫ eqToHom (conjugation.base N') ≫ j) ((translations.translationLift hi t).base z) at k
  rwa [hy] at k

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} {Q : Type b'}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  {M M' : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor}
    {c' : M'.ProductTimeCoordinate Q}
  {N N' : sources.XManifold} {i : N.base ⟶ M} {j : N'.base ⟶ M'}
  (translations : TranslationRelation (sources := sources) c N i) (translations' : TranslationRelation
    (sources := sources) c' N' j)
  (conjugation : sources.Conjugation)

variable (σ : ℝ →+ ℝ) (f : N ⟶ conjugation.bar.obj N')
variable (hi : Function.Injective i.toFun)

theorem preserves_iff (h : c'.coordinates ⁻¹' Cylinder.zero Q ⊆ Set.range j.toFun)
    (hj : Function.Injective j.toFun) :
    translations.Preserves translations' conjugation σ f ↔ ∀ t, translations'.conjugateTranslates conjugation
      (σ t) (enter N (c.domain i t) ≫ f)
      (translations.translationLift hi t ≫ f) := by
  refine ⟨fun he t => he (translations.translationLift_translates hi t), ?_⟩
  intro he Y t a b hab
  obtain ⟨u,rfl,rfl⟩ := (translations.timeLifts_related hi (|t|+1) t (lt_add_one _) a b).mpr hab
  apply (translations'.conjugateTranslates_iff conjugation h hj _ _ _).mpr
  have he' := (translations'.conjugateTranslates_iff conjugation h hj _ _ _).mp (he t)
  simpa only [Category.assoc] using! congrArg (fun k => u ≫ k) he'

end Wormholes.Source.SmoothStack.TranslationRelation

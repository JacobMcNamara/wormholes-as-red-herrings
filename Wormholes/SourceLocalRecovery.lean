module

public import Wormholes.SourceLocalTranslation
public import Wormholes.SourceLocalRestriction

/-!
# Recovering the product with time translations after restricting to a neighborhood
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TranslationRelation

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}
  (translations : TranslationRelation (sources := sources) c N i) (h : c.coordinates ⁻¹' Cylinder.zero
    SpatialFactor ⊆ Set.range i.toFun)

theorem leg_zero_base : (translations.leg h 0).base = i := by
  rw [translations.leg_base, Spacetime.ProductTimeCoordinate.translate, c.zero, Category.comp_id]

theorem leg_zero_injective (hi : Function.Injective i.toFun) :
    Function.Injective (translations.leg h 0).base.toFun := by
  rw [translations.leg_zero_base]
  exact hi

theorem leg_zero_translates (t : ℝ) {Y : sources.XManifold} (f g : Y ⟶ N) (e : translations.Translates t f g) :
    f ≫ translations.leg h 0 ≫ translations.timeTranslation h t = g ≫ translations.leg h 0 := by
  rw [translations.leg_timeTranslation, add_zero]
  apply translations.leg_agree
  rwa [sub_zero]

theorem translates_iff (hi : Function.Injective i.toFun) (t : ℝ) {Y : sources.XManifold} (f g : Y ⟶ N) :
    translations.Translates t f g ↔ f ≫ translations.leg h 0 ≫ translations.timeTranslation h t = g ≫
      translations.leg h 0 := by
  refine ⟨translations.leg_zero_translates h t f g,?_⟩
  intro e
  have eq : f.base ≫ (translations.leg h 0).base ≫ (translations.timeTranslation h t).base = g.base ≫
    (translations.leg h 0).base :=
    congrArg (fun k : Y ⟶ translations.total h => k.base) e
  rw [translations.leg_zero_base,translations.timeTranslation_base] at eq
  obtain ⟨p,⟨_,hp⟩,_⟩ := translations.lift t f g.base eq
  let _ := Spacetime.mono_of_injective _ (translations.leg_zero_injective h hi)
  let _ := mono_of_base (translations.leg h 0)
  have he : p = g := (cancel_mono (translations.leg h 0)).mp ((translations.leg_zero_translates h t f p
    hp).symm.trans e)
  exact he ▸ hp

private theorem chart_ext {a b : M.ProductTimeCoordinate SpatialFactor} (he : a.coordinates = b.coordinates)
    (hm : a.timeTranslation = b.timeTranslation) :
    a = b := by
  cases a
  cases b
  congr

theorem extend_timeChart : (translations.extend h).timeChart = c :=
  chart_ext rfl (funext (translations.timeTranslation_base h))

private theorem hext {c' : M.ProductTimeCoordinate SpatialFactor} {i' : N.base ⟶ M}
    (translations' : TranslationRelation (sources := sources) c' N i') (hc : c = c') (hi : i = i')
    (he : ∀ {Y : sources.XManifold} (t : ℝ) (f g : Y ⟶ N), translations.Translates t f g ↔
      translations'.Translates t f g) :
    HEq translations translations' := by
  subst c' i'
  have hh : @translations.Translates = @translations'.Translates := by
    funext Y t f g
    exact propext (he t f g)
  cases translations
  cases translations'
  apply heq_of_eq
  congr

theorem restrict_extend (hi : Function.Injective i.toFun) :
    HEq ((translations.extend h).restrict (translations.leg h 0) (translations.leg_zero_injective h hi))
      translations :=
  (hext translations _ (translations.extend_timeChart h).symm (translations.leg_zero_base h).symm
    (fun {_} t f g => translations.translates_iff h hi t f g)).symm

end Wormholes.Source.SmoothStack.TranslationRelation

module

public import Wormholes.SourceLocalTranslations
public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceCartesian

/-!
# Restricting the time translations to an open set
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u' b
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {SpatialFactor : Type b}
    [TopologicalSpace SpatialFactor]
  {N N' Y : sources.XManifold}

namespace TranslationRelation

variable {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {i : N.base ⟶ M}
  (translations₁ : TranslationRelation (sources := sources) c N i)

def restrict (a : N' ⟶ N) : TranslationRelation (sources := sources) c N' (a.base ≫ i) where
  Translates t f g := translations₁.Translates t (f ≫ a) (g ≫ a)
  base h := translations₁.base h
  lift := by
    intro Z t f q h
    obtain ⟨b,⟨hb,e⟩,ub⟩ := translations₁.lift t (f ≫ a) (q ≫ a.base) h
    obtain ⟨g,⟨hg,k⟩,ug⟩ := factor_base b a q hb.symm
    refine ⟨g,⟨hg,?_⟩,?_⟩
    · rw [k]
      exact e
    · rintro w ⟨hw,ew⟩
      exact ug w ⟨hw,ub (w ≫ a) ⟨congrArg (fun l => l ≫ a.base) hw,ew⟩⟩
  zero f := translations₁.zero (f ≫ a)
  add h k := translations₁.add h k
  pre := by
    intro X Z t f g h p
    rw [Category.assoc, Category.assoc]
    exact translations₁.pre h p

theorem restrict_translates (a : N' ⟶ N) (t : ℝ) (f g : Y ⟶ N') :
    (translations₁.restrict a).Translates t f g ↔ translations₁.Translates t (f ≫ a) (g ≫ a) := Iff.rfl

end TranslationRelation

namespace GermRep.TimeTranslationsOnProduct

variable (translations₂ : TimeTranslationsOnProduct sources SpatialFactor)

def timeChart : translations₂.ambient.base.ProductTimeCoordinate SpatialFactor where
  coordinates := translations₂.coordinates
  timeTranslation t := (translations₂.timeTranslation t).base
  coord := translations₂.coord

def restrict (a : N ⟶ translations₂.ambient) (ha : Function.Injective a.base.toFun) :
    TranslationRelation (sources := sources) translations₂.timeChart N a.base where
  Translates t f g := f ≫ a ≫ translations₂.timeTranslation t = g ≫ a
  base := by
    intro Z t f g h
    exact congrArg (fun k : Z ⟶ translations₂.ambient => k.base) h
  lift := by
    intro Z t f q h
    obtain ⟨g,⟨hg,k⟩,_⟩ := factor_base (f ≫ a ≫ translations₂.timeTranslation t) a q h.symm
    let _ := Spacetime.mono_of_injective a.base ha
    let _ := mono_of_base a
    exact ⟨g,⟨hg,k.symm⟩,fun w hw => (cancel_mono a).mp (hw.2.symm.trans k.symm)⟩
  zero f := by rw [translations₂.zero, Category.comp_id]
  add := by
    intro Z s t f g p h k
    rw [add_comm s t, ← translations₂.comp, ← Category.assoc a, ← Category.assoc f, h, Category.assoc, k]
  pre := by
    intro X Z t f g h p
    rw [Category.assoc, h, Category.assoc]

theorem restrict_translates (a : N ⟶ translations₂.ambient) (ha : Function.Injective a.base.toFun)
    (t : ℝ) (f g : Y ⟶ N) :
    (translations₂.restrict a ha).Translates t f g ↔ f ≫ a ≫ translations₂.timeTranslation t = g ≫ a := Iff.rfl

end GermRep.TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack

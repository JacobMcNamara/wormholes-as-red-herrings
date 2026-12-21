module

public import Wormholes.SourceTimeTranslationsPair

/-!
# Composition of inclusions preserving the time coordinate and time translations
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Inclusion

open CategoryTheory

universe u v h v' u' b c d
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {R : Type c} {S : Type d}
  [TopologicalSpace SpatialFactor] [TopologicalSpace R] [TopologicalSpace S]
  {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₂ :
    TimeTranslationsOnProduct sources R} {translations₃ : TimeTranslationsOnProduct sources S}

@[ext] theorem ext {i j : translations₁.Inclusion translations₂} (h : i.app = j.app) : i = j := by
  cases i
  cases j
  congr

def refl (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) :
    translations₁.Inclusion translations₁ where
  app := 𝟙 translations₁.ambient
  injective := Function.injective_id
  comm t := (Category.comp_id (translations₁.timeTranslation t)).trans (Category.id_comp _).symm
  time _ := rfl

@[simp] theorem refl_app (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) : (refl translations₁).app = 𝟙 translations₁.ambient := rfl

@[simp] theorem refl_zeroSlice (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) : (refl translations₁).zeroSlice = 𝟙 ((germs sources).obj translations₁.zeroSlice) :=
  (germs sources).map_id translations₁.zeroSlice

@[simp] theorem refl_cylinderRegion (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) (t : ℝ) :
    (refl translations₁).cylinderRegion t = 𝟙 ((germs sources).obj (translations₁.cylinderRegion t)) :=
  (germs sources).map_id (translations₁.cylinderRegion t)

variable (i : translations₁.Inclusion translations₂) (j : translations₂.Inclusion translations₃)

def comp : translations₁.Inclusion translations₃ where
  app := i.app ≫ j.app
  injective := j.injective.comp i.injective
  comm t := by
    rw [← Category.assoc, i.comm, Category.assoc, j.comm, Category.assoc]
  time x := (j.time (i.app.base x)).trans (i.time x)

@[simp] theorem comp_app : (i.comp j).app = i.app ≫ j.app := rfl

theorem comp_base (x : translations₁.ambient.base.space) :
    (i.comp j).app.base x = j.app.base (i.app.base x) := rfl

@[simp] theorem comp_zeroSlice : (i.comp j).zeroSlice = i.zeroSlice ≫ j.zeroSlice :=
  (germs sources).map_comp i.zeroSliceArrow j.zeroSliceArrow

@[simp] theorem comp_cylinderRegion (t : ℝ) : (i.comp j).cylinderRegion t = i.cylinderRegion t ≫ j.cylinderRegion t :=
  (germs sources).map_comp (i.cylinderRegionArrow t) (j.cylinderRegionArrow t)

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Inclusion

module

public import Wormholes.SourceTimeTranslationsPair
public import Wormholes.SourceSum

/-!
# Disjoint unions of products with time translations

The two translations induce a unique map on the total coproduct.
Its group law follows by testing the two coproduct inclusions. The
coordinates distribute the time factor over the disjoint union.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set Wormholes.Spatial.Germ

universe u v h v' u' b c
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {P' : Type c} [TopologicalSpace SpatialFactor] [TopologicalSpace P']
  (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) (translations₂ :
    TimeTranslationsOnProduct sources P')

local notation "sumCone" => Source.sumCone translations₁.ambient translations₂.ambient

def sumTimeTranslation (t : ℝ) : (sumCone).apex ⟶ (sumCone).apex :=
  ((sumCone).universal (translations₁.timeTranslation t ≫ (sumCone).leftMap) (translations₂.timeTranslation t ≫
    (sumCone).rightMap)).choose

@[reassoc] theorem sumTimeTranslation_left (t : ℝ) : (sumCone).leftMap ≫ translations₁.sumTimeTranslation translations₂ t = translations₁.timeTranslation t ≫ (sumCone).leftMap :=
  ((sumCone).universal (translations₁.timeTranslation t ≫ (sumCone).leftMap) (translations₂.timeTranslation t ≫
    (sumCone).rightMap)).choose_spec.1.1

@[reassoc] theorem sumTimeTranslation_right (t : ℝ) : (sumCone).rightMap ≫ translations₁.sumTimeTranslation translations₂ t = translations₂.timeTranslation t ≫ (sumCone).rightMap :=
  ((sumCone).universal (translations₁.timeTranslation t ≫ (sumCone).leftMap) (translations₂.timeTranslation t ≫
    (sumCone).rightMap)).choose_spec.1.2

def sumCoords : (sumCone).apex.base.space ≃ₜ ℝ × (SpatialFactor ⊕ P') :=
  (Homeomorph.sumCongr translations₁.coordinates translations₂.coordinates).trans Homeomorph.prodSumDistrib.symm

theorem sumCoords_left (x : translations₁.ambient.base.space) :
    translations₁.sumCoords translations₂ ((sumCone).leftMap.base x) = ((translations₁.coordinates x).1,Sum.inl
      (translations₁.coordinates x).2) := rfl

theorem sumCoords_right (x : translations₂.ambient.base.space) :
    translations₁.sumCoords translations₂ ((sumCone).rightMap.base x) = ((translations₂.coordinates x).1,Sum.inr
      (translations₂.coordinates x).2) := rfl

def sum : TimeTranslationsOnProduct sources (SpatialFactor ⊕ P') where
  ambient := (sumCone).apex
  coordinates := translations₁.sumCoords translations₂
  timeTranslation := translations₁.sumTimeTranslation translations₂
  coord := by
    intro t z
    rcases sumCone_cover translations₁.ambient translations₂.ambient z with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · have h : (translations₁.sumTimeTranslation translations₂ t).base ((sumCone).leftMap.base x) =
        (sumCone).leftMap.base ((translations₁.timeTranslation t).base x) :=
        congrArg (fun f : translations₁.ambient ⟶ (sumCone).apex => f.base x)
          (translations₁.sumTimeTranslation_left translations₂ t)
      rw [h,sumCoords_left,sumCoords_left,translations₁.coord]
    · have h : (translations₁.sumTimeTranslation translations₂ t).base ((sumCone).rightMap.base x) =
        (sumCone).rightMap.base ((translations₂.timeTranslation t).base x) :=
        congrArg (fun f : translations₂.ambient ⟶ (sumCone).apex => f.base x)
          (translations₁.sumTimeTranslation_right translations₂ t)
      rw [h,sumCoords_right,sumCoords_right,translations₂.coord]
  zero := by
    apply (sumCone).ext
    · rw [sumTimeTranslation_left,translations₁.zero,Category.id_comp,Category.comp_id]
    · rw [sumTimeTranslation_right,translations₂.zero,Category.id_comp,Category.comp_id]
  comp s t := by
    apply (sumCone).ext
    · rw [sumTimeTranslation_left_assoc,sumTimeTranslation_left,←
        Category.assoc,translations₁.comp,sumTimeTranslation_left]
    · rw [sumTimeTranslation_right_assoc,sumTimeTranslation_right,←
        Category.assoc,translations₂.comp,sumTimeTranslation_right]

def sumPair : translations₁.Pair translations₂ (translations₁.sum translations₂) where
  leftInclusion := ⟨(sumCone).leftMap, Sum.inl_injective, fun t =>
    (translations₁.sumTimeTranslation_left translations₂ t).symm, fun _ => rfl⟩
  rightInclusion := ⟨(sumCone).rightMap, Sum.inr_injective, fun t =>
    (translations₁.sumTimeTranslation_right translations₂ t).symm, fun _ => rfl⟩
  disjoint := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    change Sum.inr y = Sum.inl x at h
    cases h
  cover := sumCone_cover translations₁.ambient translations₂.ambient

theorem sumPair_left : (translations₁.sumPair translations₂).leftInclusion.app = (sumCone).leftMap := rfl

theorem sumPair_right : (translations₁.sumPair translations₂).rightInclusion.app = (sumCone).rightMap := rfl

theorem sumPair_universal {Y : sources.XManifold} (f : translations₁.ambient ⟶ Y) (g : translations₂.ambient ⟶
    Y) :
    ∃! m : (translations₁.sum translations₂).ambient ⟶ Y,
      (translations₁.sumPair translations₂).leftInclusion.app ≫ m = f ∧
      (translations₁.sumPair translations₂).rightInclusion.app ≫ m = g :=
  (sumCone).universal f g

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

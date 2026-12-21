module

public import Wormholes.SourceTimeTranslationsComponentsBar
public import Wormholes.SourceTranslationConjugationAtZero

/-!
# Reflection and conjugation of finite products with time translations

Check the translation equations on the coproduct legs in the category of 𝓧-manifolds. An inclusion takes orbits to orbits, so the reflections
assembled this way still fix the spatial coordinate pointwise.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory

universe u v h v' u' b c w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation}

/-- The spatial coordinate of the image is constant along each orbit. -/
theorem Inclusion.spatial {SpatialFactor : Type b} {Q : Type c} [TopologicalSpace SpatialFactor]
    [TopologicalSpace Q]
    {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₂ :
      TimeTranslationsOnProduct sources Q} (j : translations₁.Inclusion translations₂)
      {x y : translations₁.ambient.base.space}
    (h : (translations₁.coordinates x).2 = (translations₁.coordinates y).2) :
    (translations₂.coordinates (j.app.base x)).2 = (translations₂.coordinates (j.app.base y)).2 := by
  let t := (translations₁.coordinates x).1 - (translations₁.coordinates y).1
  have hx : (translations₁.timeTranslation t).base y = x := by
    apply translations₁.coordinates.injective
    rw [translations₁.coord, ← h]
    exact Prod.ext (sub_add_cancel _ _) rfl
  rw [← hx]
  change (translations₂.coordinates ((translations₁.timeTranslation t ≫ j.app).base y)).2 = _
  rw [j.comm]
  have hs := congrArg Prod.snd (translations₂.coord t (j.app.base y))
  exact hs

namespace Components

variable {ι : Type w} {D D' : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources}
  {translations₃ translations₂ : CompactTimeTranslations.{u,v,h,v',u',b} sources}
    (q : Components D translations₃) (p : Components D' translations₂)

theorem barIso_timeTranslation (f : ∀ i, (D i).translations.ambient ≅ conjugation.bar.obj
    (D' i).translations.ambient)
    (s t : ℝ) (h : ∀ i, (D i).translations.timeTranslation s ≫ (f i).hom = (f i).hom ≫ conjugation.bar.map
      ((D' i).translations.timeTranslation t)) :
    translations₃.translations.timeTranslation s ≫ (q.barIso p conjugation f).hom =
      (q.barIso p conjugation f).hom ≫ conjugation.bar.map (translations₂.translations.timeTranslation t) := by
  apply q.ext
  intro i
  rw [← Category.assoc, ← (q.leg i).comm, Category.assoc, q.leg_barIso,
    ← Category.assoc, h, Category.assoc, ← conjugation.bar.map_comp, (p.leg i).comm, conjugation.bar.map_comp,
    ← Category.assoc (q.leg i).app, q.leg_barIso, Category.assoc]

variable (r : ∀ i, (D i).translations.Reflect conjugation)

/-- Reflection on the disjoint union, with no choice of ordering. -/
def reflect : translations₃.translations.Reflect conjugation where
  reflection := q.barIso q conjugation (fun i => (r i).reflection)
  coord x := by
    obtain ⟨i,y,rfl⟩ := q.cover x
    rw [q.leg_barIso_point]
    apply Prod.ext
    · rw [(q.leg i).time, (q.leg i).time]
      exact congrArg Prod.fst ((r i).coord y)
    · have hs := congrArg Prod.snd ((r i).coord y)
      exact (q.leg i).spatial hs
  intertwine t := q.barIso_timeTranslation q (fun i => (r i).reflection) t (-t) (fun i => (r i).intertwine t)

@[reassoc] theorem reflect_zeroSlice (i : ι) :
    (q.leg i).zeroSlice ≫ (q.reflect r).zeroSlice.hom =
      (r i).zeroSlice.hom ≫ conjugation.germBar.map (q.leg i).zeroSlice :=
  (r i).inclusion_zeroSlice (q.reflect r) (q.leg i) (q.leg_barIso q conjugation (fun a => (r a).reflection) i)

variable (j : ∀ i, (D i).translations.Conjugate (D' i).translations conjugation)

/-- Conjugation compares products built with unrelated coproduct choices. -/
def conjugate : translations₃.translations.Conjugate translations₂.translations conjugation where
  conjugateIso := q.barIso p conjugation (fun i => (j i).conjugateIso)
  time x := by
    obtain ⟨i,y,rfl⟩ := q.cover x
    rw [q.leg_barIso_point, (p.leg i).time, (q.leg i).time]
    exact (j i).time y
  intertwinesTranslations t := q.barIso_timeTranslation p (fun i => (j i).conjugateIso) t t (fun i =>
    (j i).intertwinesTranslations t)

@[reassoc] theorem conjugate_zeroSlice (i : ι) :
    (q.leg i).zeroSlice ≫ (q.conjugate p j).zeroSlice.hom =
      (j i).zeroSlice.hom ≫ conjugation.germBar.map (p.leg i).zeroSlice :=
  (j i).inclusion_zeroSlice (q.conjugate p j) (q.leg i) (p.leg i)
    (q.leg_barIso p conjugation (fun a => (j a).conjugateIso) i)

end Components
end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

module

public import Wormholes.SourceLocalTranslations
public import Wormholes.SourceOverlapGlue
public import Wormholes.SourceTimeTranslations

/-!
# Extending local time symmetry by stack descent

Take one copy of the given open 𝓧-manifold for each translate. On an overlap
the change of chart uses the difference of the centers. Adding the
same time to both centers preserves these changes of chart.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold} {i : N.base ⟶ M}

namespace TranslationRelation
variable (translations : TranslationRelation (sources := sources) c N i)
  (h : c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun)

def gluing : translations.overlap.Glued := translations.overlap.glue (c.cover i h)

abbrev total : sources.XManifold := (translations.gluing h).apex

def leg (t : ℝ) : N ⟶ translations.total h := (translations.gluing h).leg t

theorem leg_base (t : ℝ) : (translations.leg h t).base = c.translate i t := (translations.gluing h).base t

theorem leg_agree {Y : sources.XManifold} {s t : ℝ} {a b : Y ⟶ N} (u : translations.Translates (s-t) a b) :
    a ≫ translations.leg h s = b ≫ translations.leg h t :=
  (translations.gluing h).agree s t a b u

theorem maps_ext {Y : sources.XManifold} {a b : translations.total h ⟶ Y} (e : a.base = b.base)
    (k : ∀ s, translations.leg h s ≫ a = translations.leg h s ≫ b) : a = b :=
  (translations.gluing h).ext (c.cover i h) e k

theorem exists_timeTranslation (t : ℝ) :
    ∃! m : translations.total h ⟶ translations.total h, m.base = c.timeTranslation t ∧ ∀ s,
      translations.leg h s ≫ m = translations.leg h (t+s) := by
  apply (translations.gluing h).universal (c.cover i h) (translations.total h) (c.timeTranslation t)
    (fun s => translations.leg h (t+s))
  · intro s
    rw [translations.leg_base,c.translate_add]
  · intro Y s r a b u
    apply translations.leg_agree
    rw [add_sub_add_left_eq_sub]
    exact u

def timeTranslation (t : ℝ) : translations.total h ⟶ translations.total h :=
    (translations.exists_timeTranslation h t).choose

theorem timeTranslation_base (t : ℝ) : (translations.timeTranslation h t).base = c.timeTranslation t :=
    (translations.exists_timeTranslation h t).choose_spec.1.1

theorem leg_timeTranslation (s t : ℝ) : translations.leg h s ≫ translations.timeTranslation h t =
    translations.leg h (t+s) :=
  (translations.exists_timeTranslation h t).choose_spec.1.2 s

theorem timeTranslation_zero : translations.timeTranslation h 0 = 𝟙 _ := by
  apply translations.maps_ext h
  · rw [translations.timeTranslation_base,c.zero]
    rfl
  · intro s
    rw [translations.leg_timeTranslation,zero_add,Category.comp_id]

theorem timeTranslation_comp (s t : ℝ) : translations.timeTranslation h s ≫ translations.timeTranslation h t =
    translations.timeTranslation h (t+s) := by
  apply translations.maps_ext h
  · change (translations.timeTranslation h s).base ≫ (translations.timeTranslation h t).base = _
    rw [translations.timeTranslation_base,translations.timeTranslation_base,translations.timeTranslation_base,c.comp]
  · intro r
    rw [← Category.assoc,translations.leg_timeTranslation,translations.leg_timeTranslation,translations.leg_timeTranslation,add_assoc]

def extend : GermRep.TimeTranslationsOnProduct sources SpatialFactor where
  ambient := translations.total h
  coordinates := c.coordinates
  timeTranslation := translations.timeTranslation h
  coord := by
    intro t x
    rw [translations.timeTranslation_base]
    exact c.coord t x
  zero := translations.timeTranslation_zero h
  comp := translations.timeTranslation_comp h

end TranslationRelation
end Wormholes.Source.SmoothStack


module

public import Wormholes.SourceLocalTranslation

/-!
# Extending a map that intertwines translations on its domain

The target can be a conjugate product. The additive map on parameters
allows either the given arrow of time or its reversal.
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


universe b'
variable {P' : Type b'} [TopologicalSpace P'] (F : GermRep.TimeTranslationsOnProduct sources P')
  (σ : ℝ →+ ℝ) (m : M ⟶ F.ambient.base) (r : N ⟶ F.ambient)

def Intertwines : Prop :=
  ∀ {Y : sources.XManifold} {s : ℝ} {a b : Y ⟶ N}, translations.Translates s a b → a ≫ r ≫
    F.timeTranslation (σ s) = b ≫ r

theorem leg_eq (hr : translations.Intertwines F σ r) {Y : sources.XManifold} {s t : ℝ}
    {a b : Y ⟶ N} (u : translations.Translates (s-t) a b) :
    a ≫ r ≫ F.timeTranslation (σ s) = b ≫ r ≫ F.timeTranslation (σ t) := by
  have e := congrArg (fun k : Y ⟶ F.ambient => k ≫ F.timeTranslation (σ t)) (hr u)
  rwa [Category.assoc,Category.assoc,F.comp,map_sub,add_sub_cancel,Category.assoc] at e

variable (hm : ∀ t, c.timeTranslation t ≫ m = m ≫ (F.timeTranslation (σ t)).base)
  (hb : r.base = i ≫ m) (hr : translations.Intertwines F σ r)

include hm hb hr in
theorem exists_map :
    ∃! a : translations.total h ⟶ F.ambient, a.base = m ∧
      ∀ s, translations.leg h s ≫ a = r ≫ F.timeTranslation (σ s) := by
  refine (translations.gluing h).universal (c.cover i h) F.ambient m (fun s => r ≫ F.timeTranslation (σ s)) ?_ ?_
  · intro s
    change r.base ≫ (F.timeTranslation (σ s)).base = (i ≫ c.timeTranslation s) ≫ m
    rw [hb,Category.assoc,Category.assoc,hm]
  · intro Z s t a b hab
    exact translations.leg_eq F σ r hr hab

def map := (translations.exists_map h F σ m r hm hb hr).choose

theorem map_base : (translations.map h F σ m r hm hb hr).base = m :=
  (translations.exists_map h F σ m r hm hb hr).choose_spec.1.1

theorem leg_map (s : ℝ) :
    translations.leg h s ≫ translations.map h F σ m r hm hb hr = r ≫ F.timeTranslation (σ s) :=
  (translations.exists_map h F σ m r hm hb hr).choose_spec.1.2 s

theorem zero_map : translations.leg h 0 ≫ translations.map h F σ m r hm hb hr = r := by
  rw [translations.leg_map,map_zero,F.zero,Category.comp_id]

theorem map_timeTranslation (t : ℝ) :
    translations.timeTranslation h t ≫ translations.map h F σ m r hm hb hr =
      translations.map h F σ m r hm hb hr ≫ F.timeTranslation (σ t) := by
  apply translations.maps_ext h
  · change (translations.timeTranslation h t).base ≫ (translations.map h F σ m r hm hb hr).base =
      (translations.map h F σ m r hm hb hr).base ≫ (F.timeTranslation (σ t)).base
    rw [translations.timeTranslation_base,translations.map_base,hm]
  · intro s
    rw [← Category.assoc,translations.leg_timeTranslation,translations.leg_map,←
      Category.assoc,translations.leg_map,
      Category.assoc,F.comp,map_add]

theorem map_unique {a : translations.total h ⟶ F.ambient} (ha : a.base = m)
    (he : translations.leg h 0 ≫ a = r)
    (hc : ∀ t, translations.timeTranslation h t ≫ a = a ≫ F.timeTranslation (σ t)) :
    a = translations.map h F σ m r hm hb hr := by
  apply (translations.exists_map h F σ m r hm hb hr).choose_spec.2
  refine ⟨ha,fun s => ?_⟩
  rw [← he,Category.assoc,← hc,← Category.assoc,translations.leg_timeTranslation,add_zero]

end TranslationRelation
end Wormholes.Source.SmoothStack

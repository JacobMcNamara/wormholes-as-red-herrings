module

public import Wormholes.SourceTimeLiftsBand
public import Wormholes.SourceLocalRecovery
public import Wormholes.SourceTimeLiftsOnOverlaps

/-!
# Extending small translations and recovering their graph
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

open GermRep

namespace TimeTranslationLifts
variable {ε : ℝ} {hi : Function.Injective i.toFun}
  (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε) {Y : sources.XManifold}

variable {r : ℝ} (hr : 0 < r) (hε : r + r ≤ ε)
  (h : c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun)
local notation "B" => part N (c.band i r)
local notation "j" => enter N (c.band i r)

theorem translates_iff (t : ℝ) (ht : |t| < ε) (f g : Y ⟶ B) :
    (translationLifts.translationsOnBand hr hε).Translates t f g ↔ translationLifts.Related t ht (f ≫ j)
      (g ≫ j) := by
  refine ⟨fun p => ?_,fun e _ => ⟨ht,e⟩⟩
  cases isEmpty_or_nonempty Y.base.space with
  | inl k =>
    obtain ⟨w,⟨_,hw⟩,_⟩ := translationLifts.exists_related t ht (f ≫ j) (g ≫ j).base
      (Spacetime.hom_ext fun x => isEmptyElim x)
    rw [empty_ext w (g ≫ j)] at hw
    exact hw
  | inr k => exact (p k).choose_spec

def extend : GermRep.TimeTranslationsOnProduct sources SpatialFactor :=
  (translationLifts.translationsOnBand hr hε).extend (c.band_cover i hr h)

def leg : B ⟶ (translationLifts.extend hr hε h).ambient :=
  (translationLifts.translationsOnBand hr hε).leg (c.band_cover i hr h) 0

theorem leg_base : (translationLifts.leg hr hε h).base = (j).base ≫ i :=
  (translationLifts.translationsOnBand hr hε).leg_zero_base (c.band_cover i hr h)

theorem extend_iff (t : ℝ) (ht : |t| < ε) (f g : Y ⟶ B) :
    f ≫ translationLifts.leg hr hε h ≫ (translationLifts.extend hr hε h).timeTranslation t = g ≫
      translationLifts.leg hr hε h ↔
      translationLifts.Related t ht (f ≫ j) (g ≫ j) := by
  have hj : Function.Injective (j).base.toFun := fun _ _ e => Subtype.ext e
  exact ((translationLifts.translationsOnBand hr hε).translates_iff (c.band_cover i hr h)
    (hi.comp hj) t f g).symm.trans
    (translationLifts.translates_iff hr hε t ht f g)

theorem of_translations (translations : TranslationRelation (sources := sources) c N i) (t : ℝ) (f g : Y ⟶ B) :
    ((translations.timeTranslationLifts hi ε).translationsOnBand hr hε).Translates t f g ↔
      (translations.restrict (j)).Translates t f g := by
  cases isEmpty_or_nonempty Y.base.space with
  | inl k =>
    refine ⟨fun _ => ?_,fun _ h' => isEmptyElim h'.some⟩
    obtain ⟨w,⟨_,hw⟩,_⟩ := (translations.restrict (j)).lift t f g.base
      (Spacetime.hom_ext fun y => isEmptyElim y)
    rwa [empty_ext w g] at hw
  | inr k =>
    refine ⟨fun p => ?_,fun e _ => ?_⟩
    · obtain ⟨ht,u⟩ := p k
      exact (translations.timeLifts_related hi ε t ht _ _).mp u
    · have ht := (c.small_translation i r t f.base g.base ((translations.restrict (j)).base e)).trans_le hε
      exact ⟨ht,(translations.timeLifts_related hi ε t ht _ _).mpr e⟩

end TimeTranslationLifts
end Wormholes.Source.SmoothStack


module

public import Wormholes.SourceTimeLifts

/-!
# Time translations on the overlaps of two time charts

Restrict a local time translation to points where both the
original point and its translate lie in the chosen chart.
This gives the lift of the translation to an 𝓧-preserving
local diffeomorphism on that domain.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TranslationRelation

open CategoryTheory Wormholes.Spatial.Germ GermRep

universe u v h v' u' b
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {SpatialFactor : Type b}
    [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}
  (translations : TranslationRelation (sources := sources) c N i) (hi : Function.Injective i.toFun)

include hi in
theorem translates_unique {Y : sources.XManifold} {t : ℝ} {a b b' : Y ⟶ N}
    (hb : translations.Translates t a b) (hb' : translations.Translates t a b') : b = b' := by
  let _ := Spacetime.mono_of_injective i hi
  have e : b'.base = b.base := (cancel_mono i).mp ((translations.base hb').symm.trans (translations.base hb))
  exact (translations.lift t a b.base (translations.base hb)).unique ⟨rfl,hb⟩ ⟨e,hb'⟩

def translationLift (t : ℝ) : part N (c.domain i t) ⟶ N :=
  (translations.lift t (enter N (c.domain i t)) (c.translateOnOverlap i hi t)
    (c.translateOnOverlap_base i hi t).symm).choose

theorem translationLift_base (t : ℝ) : (translations.translationLift hi t).base = c.translateOnOverlap i hi t :=
  (translations.lift t (enter N (c.domain i t)) (c.translateOnOverlap i hi t)
    (c.translateOnOverlap_base i hi t).symm).choose_spec.1.1

theorem translationLift_translates (t : ℝ) : translations.Translates t (enter N (c.domain i t))
    (translations.translationLift hi t) :=
  (translations.lift t (enter N (c.domain i t)) (c.translateOnOverlap i hi t)
    (c.translateOnOverlap_base i hi t).symm).choose_spec.1.2

def timeTranslationLifts (ε : ℝ) : TimeTranslationLifts (sources := sources) c N i hi ε where
  translateOnOverlap t _ := translations.translationLift hi t
  base t _ := translations.translationLift_base hi t
  comp := by
    intro s t _ _ _ Y a b e hab hae
    have hs := translations.pre (translations.translationLift_translates hi s) a
    rw [hab,hae] at hs
    exact translations.translates_unique hi (translations.add hs (translations.pre
      (translations.translationLift_translates hi t) b))
      (translations.pre (translations.translationLift_translates hi (s+t)) e)

theorem timeLifts_related (ε t : ℝ) (ht : |t| < ε) {Y : sources.XManifold} (a b : Y ⟶ N) :
    (translations.timeTranslationLifts hi ε).Related t ht a b ↔ translations.Translates t a b := by
  have forward {v : Y ⟶ N} (h : (translations.timeTranslationLifts hi ε).Related t ht a v) :
    translations.Translates t a v := by
    obtain ⟨u,rfl,rfl⟩ := h
    exact translations.pre (translations.translationLift_translates hi t) u
  refine ⟨forward,fun h => ?_⟩
  obtain ⟨v,⟨_,hv⟩,_⟩ := (translations.timeTranslationLifts hi ε).exists_related t ht a b.base
    (translations.base h)
  rwa [translations.translates_unique hi (forward hv) h] at hv

end Wormholes.Source.SmoothStack.TranslationRelation

module

public import Wormholes.SourceTraceComponentsPeriod
public import Wormholes.SourceTraceComponentsVariation

/-!
# Regularity of all changes by an integer period

The n-th iterate as an 𝓧-isomorphism factors as a fixed automorphism followed by
translation through a linear function of the parameter. This works for
negative powers without an additional topology on inverse maps.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

open CategoryTheory

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations : TimeTranslationsOnProduct sources
    SpatialFactor} (a : translations.VerticalAut)

theorem power_translate (t : ℝ) (n : ℤ) :
    a.power t n = a.power 0 n ≫ translations.timeTranslation (n • t) := by
  have e : (a.deck 0).hom = a.iso.hom := by
    change a.iso.hom ≫ translations.timeTranslation 0 = _
    rw [translations.zero,Category.comp_id]
  have step (m : ℤ) :
      (a.power 0 m ≫ translations.timeTranslation (m • t)) ≫ (a.deck t).hom =
        a.power 0 (m+1) ≫ translations.timeTranslation ((m+1) • t) := by
    rw [a.power_add,a.power_one,e,add_zsmul,one_zsmul]
    change (a.power 0 m ≫ translations.timeTranslation (m • t)) ≫ a.iso.hom ≫ translations.timeTranslation t = _
    rw [Category.assoc,← Category.assoc (translations.timeTranslation _),a.comm,Category.assoc,
      translations.comp,Category.assoc,add_comm t]
  induction n using Int.induction_on with
  | zero => rw [power_zero,power_zero,zero_smul,translations.zero,Category.id_comp]
  | succ i ih => rw [power_add,power_one,ih,step]
  | pred i ih =>
    apply (cancel_mono (a.deck t).hom).mp
    rw [power_sub_one,ih,step,sub_add_cancel]

theorem locallyVaries_power {mapTopology : sources.EnrichedXLocalDiffeomorphTopology} {k : ℕ∞}
    (h : mapTopology.LocallyVaries k translations.timeTranslation) (n : ℤ) :
    mapTopology.LocallyVaries k (fun t => a.power t n) := by
  have hr : ContDiff ℝ k (fun t : ℝ => n • t) := by
    simp only [zsmul_eq_mul]
    exact contDiff_const.mul contDiff_id
  rw [show (fun t => a.power t n) = _ from funext fun t => a.power_translate t n]
  exact (h.reparam hr).pre (a.power 0 n)

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

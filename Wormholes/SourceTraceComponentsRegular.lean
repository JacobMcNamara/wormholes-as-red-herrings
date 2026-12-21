module

public import Wormholes.SourceTraceComponentsPowers
public import Wormholes.SourceTraceComponentsProper
public import Wormholes.SourceTraceComponentsQuotient

/-!
# The positive-time quotient as a charted family

On the total family of pairs of points, dividing their time difference
by the positive period recovers the transformation index. The closed
embedding of the integers in the reals thus gives joint properness.
A slightly longer compact cylinder region meets every orbit for nearby periods.

Continuity here uses compatibility of the topologies on 𝓧(M) with
gluing and the parameter dependence of the chosen local time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

open CategoryTheory Filter Set EnrichedXLocalDiffeomorphTopology GeometricAmplitude
open scoped Topology ContDiff

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {mapTopology : sources.EnrichedXLocalDiffeomorphTopology}
    {k : ℕ∞}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations : TimeTranslationsOnProduct sources
    SpatialFactor} (a : translations.VerticalAut)

local notation "Pos" => Ioi (0 : ℝ)

private def recover (translations : TimeTranslationsOnProduct sources SpatialFactor)
    (z : Pos × translations.ambient.base.space × translations.ambient.base.space) :
    ℝ × Pos × translations.ambient.base.space :=
  (((translations.coordinates z.2.2).1 - (translations.coordinates z.2.1).1) / z.1.val,z.1,z.2.1)

private theorem recover_power (t : Pos) (n : ℤ) (x : translations.ambient.base.space) :
    recover translations (t,x,(a.power t.val n).base x) = ((n : ℝ),t,x) := by
  simp only [recover,a.power_coord,zsmul_eq_mul,add_sub_cancel_right,
    mul_div_cancel_right₀ _ (ne_of_gt t.property)]

theorem power_free (t : Pos) (x : translations.ambient.base.space) :
    Function.Injective (fun n : ℤ => (a.power t.val n).base x) := by
  intro m n e
  have h : ((m : ℝ),t,x) = ((n : ℝ),t,x) := by
    rw [← a.recover_power, ← a.recover_power, show (a.power t.val m).base x = _ from e]
  exact Int.cast_injective (Prod.mk.inj h).1

theorem proper_power :
    IsProperMap (orbitGraph Pos (fun n t => a.power t n)) := by
  have h : Continuous (recover translations) := by
    have e := translations.coordinates.continuous
    exact ((((e.comp continuous_snd.snd).fst.sub (e.comp continuous_snd.fst).fst).div
      (continuous_subtype_val.comp continuous_fst) (fun z => ne_of_gt z.1.property)).prodMk
        (continuous_fst.prodMk continuous_snd.fst))
  apply isProperMap_of_comp_of_t2 _ h
  · have e : (recover translations) ∘ (orbitGraph Pos (fun n t => a.power t n)) =
        Prod.map ((↑) : ℤ → ℝ) id := by
      funext z
      exact a.recover_power _ _ _
    rw [e]
    exact Int.isClosedEmbedding_coe_real.isProperMap.prodMap isProperMap_id
  · have e : orbitGraph Pos (fun n t => a.power t n) =
        fun z : ℤ × Pos × translations.ambient.base.space =>
          (z.2.1,z.2.2,translations.coordinates.symm ((z.1 : ℝ) * z.2.1.val +
            (translations.coordinates z.2.2).1,(translations.coordinates z.2.2).2)) := by
      funext z
      refine Prod.ext rfl (Prod.ext rfl ?_)
      apply translations.coordinates.injective
      simp only [orbitGraph,a.power_coord,zsmul_eq_mul,Homeomorph.apply_symm_apply]
    rw [e]
    have c : Continuous ((↑) : ℤ → ℝ) := continuous_of_discreteTopology
    have d := translations.coordinates.continuous
    exact continuous_snd.fst.prodMk (continuous_snd.snd.prodMk (translations.coordinates.symm.continuous.comp
      ((((c.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd.fst)).add
        (d.comp continuous_snd.snd).fst).prodMk (d.comp continuous_snd.snd).snd)))

theorem charted [CompactSpace SpatialFactor] (hv : mapTopology.LocallyVaries k translations.timeTranslation)
    {d : Pos → sources.ClosedIsoClass}
    (hd : ∀ t : Pos, ClosureClass ((germs sources).map (a.deckInclusion t.property))
      (translations.start t.property) (d t)) :
    mapTopology.Charted k d := by
  choose m q hq using fun t => ClosureClass.iff_deck_quotient.mp (hd t)
  have h (s : Pos) : a.IsDeckQuotient s.val (q s) := (hq s).1
  rw [show d = _ from funext fun s => (hq s).2.symm]
  refine charted_of_proper m q (fun n t => a.power t n) (a.locallyVaries_power hv)
    a.proper_power (fun n s => a.power_invariant (h s).period n) ?_ ?_
  · intro s x y e
    obtain ⟨n,hn⟩ := (h s).fibers x y e
    exact ⟨n,hn,fun j hj => a.power_free s x (hj.trans hn.symm)⟩
  · intro t
    refine ⟨(translations.cylinderRegion (t.val+1)).carrier,translations.compact_cylinderRegion _,?_⟩
    have ht : ∀ᶠ s : Pos in 𝓝 t, s.val < t.val + 1 :=
      (continuous_subtype_val.tendsto t).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [ht] with s hs
    intro y
    obtain ⟨x,hx⟩ := (h s).cylinderRegion_onto s.property y
    exact ⟨x.val,Icc_subset_Icc_right hs.le x.property,hx⟩

theorem continuousOn [CompactSpace SpatialFactor] {structureTopology : sources.XStructureTopology}
    (hT : structureTopology.RespectsCharts mapTopology k)
    (hv : mapTopology.LocallyVaries k translations.timeTranslation) {d : ℝ → sources.ClosedIsoClass}
    (hd : ∀ t (ht : 0 < t), ClosureClass ((germs sources).map (a.deckInclusion ht)) (translations.start ht)
      (d t)) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn d Pos :=
  hT.continuousOn (a.charted hv (fun t => hd t.val t.property))

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

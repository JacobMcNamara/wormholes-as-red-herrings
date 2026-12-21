module

public import Wormholes.SourceContinuousGerm
public import Wormholes.SourceRegionFamily

/-!
# Fixed parameters for the points of a short cylinder

For 0 < t in the chart, identify [0,1] × B with [0,t] × B by
(u,x) ↦ (ut,x). The point map is jointly continuous in t, u and x.
The endpoint equations match u = 0 and u = 1 with the two boundary
identifications of the short cylinder.

This rescaling is only used to compare points in compact spaces.
The 𝓧-structure is restricted from the ambient time chart. Its
identification at the final boundary comes from the given time
translation, without pulling it back along the rescaling.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
variable {K L R : Set N.base.space} {s t : ℝ}


variable {translations} {I : Set ℝ}

abbrev UnitIntervalProduct (SpatialFactor : Type u) := ↥(Icc (0 : ℝ) 1) × SpatialFactor

/-- The parametrization names the points of the cylinder region. It is not used to
pull back the 𝓧-structure. -/
theorem Short.coordinates [CompactSpace SpatialFactor] (h : translations.Short t) :
    ∃ e : UnitIntervalProduct SpatialFactor ≃ₜ (translations.cylinderRegion t).carrier,
      ∀ y, timeCoordinate.coord (e y).val = (y.1.val * t,y.2) := by
  let a (y : UnitIntervalProduct SpatialFactor) := (y.1.val * t,y.2)
  have ha (y : UnitIntervalProduct SpatialFactor) : (a y).1 ∈ Icc 0 t :=
    ⟨mul_nonneg y.1.property.1 h.pos.le,
      mul_le_of_le_one_left h.pos.le y.1.property.2⟩
  have ex (y : UnitIntervalProduct SpatialFactor) : ∃ x : (translations.cylinderRegion t).carrier,
    timeCoordinate.coord x.val = a y := by
    obtain ⟨x,hx⟩ := h.cover (a y) ⟨(neg_nonpos.mpr h.pos.le).trans (ha y).1,(ha y).2⟩
    exact ⟨⟨x,show (timeCoordinate.coord x).1 ∈ Icc 0 t from hx.symm ▸ ha y⟩,hx⟩
  choose f he using ex
  have hc : Continuous f := by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff,timeCoordinate.embedding.isEmbedding.continuous_iff]
    simp only [Function.comp_def,he,a]
    exact (continuous_fst.subtype_val.mul continuous_const).prodMk continuous_snd
  have hb : Function.Bijective f := by
    constructor
    · intro y z e
      have k : a y = a z := by rw [← he,← he,e]
      exact Prod.ext (Subtype.ext (mul_right_cancel₀ h.pos.ne' (congrArg Prod.fst k)))
        (congrArg (@Prod.snd ℝ SpatialFactor) k)
    · intro x
      have hx : (timeCoordinate.coord x.val).1 ∈ Icc 0 t := x.property
      have b : (timeCoordinate.coord x.val).1 / t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 h.pos.le,div_le_one_of_le₀ hx.2 h.pos.le⟩
      refine ⟨(⟨_,b⟩,(timeCoordinate.coord x.val).2),Subtype.ext (timeCoordinate.embedding.injective ?_)⟩
      rw [he]
      exact Prod.ext (div_mul_cancel₀ _ h.pos.ne') rfl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc,he⟩

variable [CompactSpace SpatialFactor]

def Short.param (h : translations.Short t) : UnitIntervalProduct SpatialFactor ≃ₜ (translations.cylinderRegion
    t).carrier :=
  h.coordinates.choose

theorem Short.coord_param (h : translations.Short t) (y : UnitIntervalProduct SpatialFactor) :
    timeCoordinate.coord (h.param y).val = (y.1.val * t,y.2) := h.coordinates.choose_spec y

theorem continuous_param (h : ∀ t : I, translations.Short t.val) :
    Continuous (Y := N.base.space) (fun z : I × UnitIntervalProduct SpatialFactor => (((h z.1).param z.2).val :
      N.base.space)) := by
  rw [timeCoordinate.embedding.isEmbedding.continuous_iff]
  have e : timeCoordinate.coord ∘ (fun z : I × UnitIntervalProduct SpatialFactor =>
      show N.base.space from ((h z.1).param z.2).val) =
      fun z => (z.2.1.val * z.1.val,z.2.2) :=
    funext fun z => (h z.1).coord_param z.2
  rw [e]
  exact (continuous_snd.fst.subtype_val.mul continuous_fst.subtype_val).prodMk
    continuous_snd.snd

theorem continuous_cylinderRegion_parametrization (h : ∀ t : I, translations.Short t.val) :
    ContinuousParametrization N (fun t : I => (translations.cylinderRegion t.val).carrier) := by
  refine ⟨UnitIntervalProduct SpatialFactor,inferInstance,inferInstance,fun t x => ((h t).param x).val,
    continuous_param h,fun t => ⟨Subtype.val_injective.comp (h t).param.injective,?_⟩⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ((h t).param z).property
  · intro hx
    obtain ⟨z,e⟩ := (h t).param.surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val e⟩


def timeLevel (translations : LocalTimeTranslations (sources := sources) N timeCoordinate) (a : Icc (0 : ℝ) 1) :
    C(translations.zeroSlice.carrier,UnitIntervalProduct SpatialFactor) where
  toFun x := (a,(timeCoordinate.coord x.val).2)
  continuous_toFun :=
    continuous_const.prodMk (timeCoordinate.embedding.continuous.comp continuous_subtype_val).snd

theorem Short.at_start (h : translations.Short t) (x : translations.zeroSlice.carrier) :
    point (start h) x = h.param (translations.timeLevel ⟨0,left_mem_Icc.mpr zero_le_one⟩ x) := by
  apply Subtype.ext
  apply timeCoordinate.embedding.injective
  rw [start_coord,h.coord_param]
  exact Prod.ext (show (timeCoordinate.coord x.val).1 = 0 * t from
    (show (timeCoordinate.coord x.val).1 = 0 from x.property).trans (zero_mul t).symm) rfl

theorem Short.at_finish (h : translations.Short t) (x : translations.zeroSlice.carrier) :
    point (finish h) x = h.param (translations.timeLevel ⟨1,right_mem_Icc.mpr zero_le_one⟩ x) := by
  apply Subtype.ext
  apply timeCoordinate.embedding.injective
  rw [finish_coord,h.coord_param]
  exact Prod.ext (one_mul t).symm rfl

end LocalTimeTranslations
end Wormholes.Source.SmoothStack

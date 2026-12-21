module

public import Wormholes.SourceShortCylinderBoundaries
public import Wormholes.SourceCylinderModelGluing
public import Wormholes.SourceSliceTranslations

/-!
# Continuity of short cylinders in a fixed collar

For the auxiliary gluing criterion, require the class of C_B(β)
with both boundary identifications to vary continuously on some
interval 0 < β < ε. The bound ε may depend on the collar. Passing
to the product with time translations leaves the domain of the
boundary maps fixed. See `SourceContinuousGerm` for the hypothesis
of Theorem 1.1 on the local time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open Set Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {structureTopology : sources.XStructureTopology}

namespace LocalTimeTranslations

variable {N : sources.XManifold} {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]
    [CompactSpace SpatialFactor]
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
    (U : GluingTopology structureTopology)

/-- Continuity of sufficiently short cylinders with their boundary identifications entirely inside
the original coordinate patch. -/
def ShortLengths : Prop :=
  letI := U.onRegions
  ∃ (ε : ℝ) (_ : 0 < ε) (k : ∀ t ∈ Ioo 0 ε, Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord),
    Continuous (fun t : Ioo 0 ε => (translations.localInterval t.property.1 (k t t.property)).ofRegion)

theorem shortLengths_iff : translations.ShortLengths U ↔ U.Short translations.extended.lengths := by
  let _ := U.onRegions
  constructor
  · rintro ⟨ε,hε,k,h⟩
    refine ⟨ε,hε,?_⟩
    simpa only [localInterval_class] using h
  · rintro ⟨δ,hδ,h⟩
    obtain ⟨ε,hε,k⟩ := short_width N timeCoordinate
    have l (t : ℝ) (ht : t ∈ Ioo 0 (min δ ε)) := k t
      ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    refine ⟨min δ ε, lt_min hδ hε,l,?_⟩
    let j : Ioo 0 (min δ ε) → Ioo 0 δ := fun t =>
      ⟨t,t.property.1,t.property.2.trans_le (min_le_left _ _)⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    simpa only [localInterval_class,Function.comp_def,j] using h.comp hj

end LocalTimeTranslations

namespace GermRep.Slice

variable {boundaryModel : Set ModelSpace} {s : Slice sources boundaryModel}

/-- The local hypothesis on a single identified slice, before choosing
any reflection, conjugation, or family of slices. -/
def TranslationCollar.ShortLengths (d : s.TranslationCollar) (U : GluingTopology structureTopology) : Prop :=
  letI : CompactSpace s.germRep.carrier := isCompact_iff_compactSpace.mp s.compact
  d.action.ShortLengths U

namespace Domain.Reflection.Translations

variable {conjugation : sources.Conjugation} {D : Domain conjugation boundaryModel} {R : D.Reflection}

theorem shortLengths_iff (d : R.Translations) (hf : R.FixesSlices) (U : GluingTopology structureTopology) :
    (d.connected hf).ShortLengths U ↔ ∀ X, (d.localAction X).ShortLengths U := by
  apply forall_congr'
  intro X
  let _ : CompactSpace (D.inclusion.obj X).germRep.carrier :=
    isCompact_iff_compactSpace.mp (D.inclusion.obj X).compact
  exact ((d.localAction X).action.shortLengths_iff U).symm

end Domain.Reflection.Translations
end GermRep.Slice
end Wormholes.Source.SmoothStack

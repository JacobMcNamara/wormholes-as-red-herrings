module

public import Wormholes.SourceZeroSliceFamily
public import Wormholes.SourceGermBoundary
public import Wormholes.SourceTraceComponentsRegular

/-!
# The closed 𝓧-manifold obtained by identifying the ends of a cylinder

Let a be an 𝓧-automorphism of the product, over the identity
on points and commuting with all time translations. For t > 0
identify the ends of the compact cylinder using a followed
by translation by t. This gives a well-defined 𝓧-isomorphism
class. The ordinary trace (3.28) uses the extension of θ_B.
The general construction here can be made before choosing ρ_B.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

open CategoryTheory Set GeometricAmplitude
open scoped ContDiff

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  {translations : TimeTranslationsOnProduct sources SpatialFactor} (a : translations.VerticalAut) {t : ℝ}

theorem carries (s : Set translations.ambient.base.space) :
    CarriesSide ((germs sources).map a.zeroSlice.hom) s s := by
  refine ⟨_,𝟙 _,(shrink sources).id_mem _,a.zeroSlice.hom,by
    rw [(germs sources).map_id,Category.id_comp],?_⟩
  intro x
  change a.iso.hom.base x ∈ s ↔ x ∈ s
  rw [a.fixed]

theorem deckInclusion_image (ht : 0 < t) :
    spatialImage ((germs sources).map (a.deckInclusion ht)) = spatialImage (translations.finish ht) := by
  rw [a.deckInclusion_germ]
  exact spatialImage_pre_iso ((germs sources).mapIso a.zeroSlice) _

variable [LocallyCompactSpace ModelSpace] [CompactSpace SpatialFactor]

theorem unique_class (ht : 0 < t) :
    ∃! d : sources.ClosedIsoClass, ClosureClass ((germs sources).map (a.deckInclusion ht))
      (translations.start ht) d := by
  apply existsUnique_closed_gluing translations.zeroSliceSides _ _ translations.compact_zeroSlice
    (translations.compact_cylinderRegion t) _ (translations.start_injective ht)
  · rw [← disjoint_points,a.deckInclusion_image]
    exact (translations.separate ht).symm
  · rw [a.deckInclusion_germ]
    exact (translations.finish_omits ht).pre (a.carries _)
  · exact translations.start_omits ht
  · rw [translations.boundary ht,a.deckInclusion_image,union_comm]
  · intro x y h
    rw [a.deckInclusion_germ, point_comp, point_comp, a.fixed_zeroSlice, a.fixed_zeroSlice] at h
    exact translations.finish_injective ht h

/-- Use the empty 𝓧-manifold outside the domain of positive periods. -/
def periodicClass (s : ℝ) : sources.ClosedIsoClass :=
  if h : 0 < s then (a.unique_class h).choose else 1

theorem periodicClass_spec (ht : 0 < t) :
    ClosureClass ((germs sources).map (a.deckInclusion ht)) (translations.start ht) (a.periodicClass t) := by
  rw [periodicClass,dite_eq_left ht]
  exact (a.unique_class ht).choose_spec.1

theorem periodicClass_iff (ht : 0 < t) (closedClass : sources.ClosedIsoClass) :
    ClosureClass ((germs sources).map (a.deckInclusion ht)) (translations.start ht) closedClass ↔ closedClass =
      a.periodicClass t :=
  ⟨fun h => h.unique (a.periodicClass_spec ht),fun e => e.symm ▸ a.periodicClass_spec ht⟩

theorem periodicClass_quotient (ht : 0 < t) :
    ∃ (b : sources.ClosedXManifold) (q : translations.ambient ⟶ sources.underlying b),
      a.IsDeckQuotient t q ∧ sources.classOf b.1 b.2 = a.periodicClass t :=
  ClosureClass.iff_deck_quotient.mp (a.periodicClass_spec ht)

variable {mapTopology : sources.EnrichedXLocalDiffeomorphTopology} {k : ℕ∞}

theorem periodicClass_charted (hv : mapTopology.LocallyVaries k translations.timeTranslation) :
    mapTopology.Charted k (fun s : Ioi (0 : ℝ) => a.periodicClass s) :=
  a.charted hv fun s => a.periodicClass_spec s.property

theorem periodicClass_continuous {structureTopology : sources.XStructureTopology}
    (ht : structureTopology.RespectsCharts mapTopology k)
    (hv : mapTopology.LocallyVaries k translations.timeTranslation) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn a.periodicClass (Ioi 0) :=
  a.continuousOn ht hv fun _ hs => a.periodicClass_spec hs

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

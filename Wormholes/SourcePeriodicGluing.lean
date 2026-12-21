module

public import Wormholes.SourceGluingFixedBoundary
public import Wormholes.SourceClosedManifoldGluing
public import Wormholes.SourceCylinderBoundaryMaps
public import Wormholes.SourceTimeTranslationsAdd
public import Wormholes.SourceZeroSliceFamily
public import Wormholes.SourceGermBoundary

/-!
# Periodic families by gluing to a fixed interval

The identification of the two ends may be any 𝓧-automorphism
of the slice preserving the outgoing side. Only the short *untwisted*
intervals are required to depend continuously on the parameter β.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {S : sources.GermRep}

open GeometricAmplitude

namespace TimeTranslationsOnProduct

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] [CompactSpace SpatialFactor]
  [LocallyCompactSpace ModelSpace] (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

theorem add_gluedRegions (hs : 0 < s) (ht : 0 < t) :
    GluedRegions (translations.finish hs) (translations.start ht) (translations.left hs ht)
      (translations.right hs ht) := by
  apply HasGluing.gluedRegions _ (translations.add_pushout hs ht)
  exact exists_gluing translations.zeroSliceSides _ _ translations.compact_zeroSlice
    (translations.compact_cylinderRegion s) (translations.compact_cylinderRegion t)
    (translations.finish_injective hs) (translations.start_injective ht) (translations.finish_omits hs)
      (translations.start_omits ht)

variable (a : (germs sources).obj translations.zeroSlice ≅ (germs sources).obj translations.zeroSlice)

theorem interval_glues (hs : 0 < s) (ht : 0 < t) {closedClass : sources.ClosedIsoClass}
    (ha : OmitsSide (S := translations.zeroSlice) (X := translations.cylinderRegion t) (a.hom ≫
      translations.finish ht) translations.zeroSliceSides.future)
    (d : ClosureClass (a.hom ≫ translations.finish (add_pos hs ht)) (translations.start (add_pos hs ht))
      closedClass) :
    (translations.interval hs).Glues (translations.complement a ht) closedClass := by
  have hm := (opposite_sides translations.zeroSliceSides (translations.finish_omits hs)
    (translations.start_omits ht)).1
  have hn := (opposite_sides translations.zeroSliceSides ha (translations.start_omits hs)).1.symm
  have hj := (hm.sum_desc hn translations.compact_zeroSlice translations.compact_zeroSlice).hasGluing
    (sum_compact translations.compact_zeroSlice translations.compact_zeroSlice)
      (translations.compact_cylinderRegion s) (translations.compact_cylinderRegion t)
    (translations.interval hs).injective (translations.complement a ht).injective
  exact RegionWithBoundaryMap.glues_of_loop (s := translations.start hs) (t := a.hom ≫ translations.finish ht)
    translations.compact_zeroSlice translations.compact_zeroSlice rfl rfl (translations.add_gluedRegions hs ht)
      (translations.start_left hs ht)
    (by erw [Category.assoc,translations.finish_right]) hj d.symm

theorem continuousOn_closures {structureTopology : sources.XStructureTopology}
    (L : GluingTopology structureTopology)
    (hx : L.Short translations.lengths) (d : ℝ → sources.ClosedIsoClass)
    (ha : ∀ {t : ℝ} (ht : 0 < t),
      OmitsSide (S := translations.zeroSlice) (X := translations.cylinderRegion t) (a.hom ≫
        translations.finish ht) translations.zeroSliceSides.future)
    (hd : ∀ {t : ℝ} (ht : 0 < t), ClosureClass (a.hom ≫ translations.finish ht) (translations.start ht) (d t)) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn d (Ioi 0) := by
  exact L.glue_short (sum_compact translations.compact_zeroSlice translations.compact_zeroSlice) hx
    (fun t => (translations.complement a t.property).ofRegion) d
    (fun s t => translations.interval_glues a s.property t.property (ha _) (hd _))

end TimeTranslationsOnProduct
end Wormholes.Source.SmoothStack.GermRep

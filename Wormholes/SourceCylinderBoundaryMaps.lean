module

public import Wormholes.SourceRegionWithBoundary
public import Wormholes.SourceGermSumInj
public import Wormholes.SourceTimeTranslationsSides
public import Wormholes.SourceGermFamilyMap

/-!
# The region between two time slices and its boundary identifications

For the first region take the final and initial inclusions in that
order. For the complementary region use the opposite order and compose
the final inclusion with the specified 𝓧-automorphism of the germ at
time zero. Using θ in this identification gives the trace (3.28).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {S : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

theorem spatialImage_sum_desc {C D X : sources.GermRep}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (p : germOf C ⟶ germOf X) (q : germOf D ⟶ germOf X) :
    spatialImage (S := sum C D) ((germSumCone hc hd).desc p q) =
      spatialImage p ∪ spatialImage q := by
  let u := germSumCone hc hd
  let f : germOf (sum C D) ⟶ germOf X := u.desc p q
  have hl (x : C.carrier) : point f (point u.leftMap x) = point p x := by
    exact (point_comp (Y := sum C D) u.leftMap f x).symm.trans
      (congrArg (fun a => point a x) (u.desc_left p q))
  have hr (y : D.carrier) : point f (point u.rightMap y) = point q y := by
    exact (point_comp (Y := sum C D) u.rightMap f y).symm.trans
      (congrArg (fun a => point a y) (u.desc_right p q))
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change (point f w).val ∈ _
    rcases germSumCone_cover hc hd w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨x,congrArg Subtype.val (hl x).symm⟩
    · exact Or.inr ⟨y,congrArg Subtype.val (hr y).symm⟩
  · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
    · exact ⟨point u.leftMap x,congrArg Subtype.val (hl x)⟩
    · exact ⟨point u.rightMap y,congrArg Subtype.val (hr y)⟩

namespace TimeTranslationsOnProduct

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] [CompactSpace SpatialFactor]
  (translations : TimeTranslationsOnProduct sources SpatialFactor) {t : ℝ}

/-- Both boundary identifications of the short cylinder are untwisted. -/
def interval (ht : 0 < t) : RegionWithBoundaryMap (sum translations.zeroSlice translations.zeroSlice) where
  region := translations.cylinderRegion t
  compact := translations.compact_cylinderRegion t
  boundaryMap := (germSumCone translations.compact_zeroSlice translations.compact_zeroSlice).desc
    (translations.finish ht) (translations.start ht)
  injective := sum_desc_injective _ _ _ _ (translations.finish_injective ht) (translations.start_injective ht)
    (disjoint_points.mp (translations.separate ht).symm)
  boundary := by rw [spatialImage_sum_desc,translations.boundary ht,union_comm]

def lengths (t : Ioi (0 : ℝ)) : RegionWithBoundaryMap.Class (sum translations.zeroSlice
    translations.zeroSlice) :=
  (translations.interval t.property).ofRegion

def complement (a : germOf translations.zeroSlice ≅ germOf translations.zeroSlice) (ht : 0 < t) :
    RegionWithBoundaryMap (sum translations.zeroSlice translations.zeroSlice) where
  region := translations.cylinderRegion t
  compact := translations.compact_cylinderRegion t
  boundaryMap := (germSumCone translations.compact_zeroSlice translations.compact_zeroSlice).desc
    (translations.start ht) (a.hom ≫ translations.finish ht)
  injective := by
    refine sum_desc_injective translations.compact_zeroSlice translations.compact_zeroSlice
      (translations.start ht)
      (a.hom ≫ translations.finish ht) (translations.start_injective ht) ?_ ?_
    · intro x y h
      rw [point_comp,point_comp] at h
      exact (homeomorph a).injective (translations.finish_injective ht h)
    · rw [← disjoint_points,spatialImage_pre_iso]
      exact translations.separate ht
  boundary := by rw [spatialImage_sum_desc,spatialImage_pre_iso,translations.boundary ht]

end TimeTranslationsOnProduct
end Wormholes.Source.SmoothStack.GermRep

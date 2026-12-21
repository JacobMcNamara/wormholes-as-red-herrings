module

public import Wormholes.SourceShortCylinderEnds
public import Wormholes.SourceCylinderBoundaryMaps
public import Wormholes.SourceGermInterior

/-!
# Both boundaries of a short cylinder in the original collar

Use two copies of the slice at time zero in the extended product to
parametrize the boundary. The region itself lies in the original
collar. For each boundary identification first apply the inverse
comparison of the two germs at time zero.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Set Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

local notation "germOf" => Functor.obj (germs sources)

/-- A specified boundary identification on an 𝓧-isomorphic germ of spacetime gives another
representative of the same region with boundary identification. -/
def GermRep.RegionWithBoundaryMap.onIso {S X : sources.GermRep} (x : RegionWithBoundaryMap S)
    (e : germOf X ≅ germOf x.region) (f : germOf S ⟶ germOf X) (h : f ≫ e.hom = x.boundaryMap) :
    RegionWithBoundaryMap S := by
  let _ := isCompact_iff_compactSpace.mp x.compact
  have hk : IsCompact X.carrier := isCompact_iff_compactSpace.mpr (homeomorph e.symm).compactSpace
  have he (z : S.carrier) : point e.hom (point f z) = point x.boundaryMap z := by
    rw [← point_comp, h]
  refine ⟨X,hk,f,?_,?_⟩
  · intro y z hy
    exact x.injective ((he y).symm.trans ((congrArg (point e.hom) hy).trans (he z)))
  · have hf (y : X.carrier) :
        (point e.hom y).val ∈ spatialImage x.boundaryMap ↔ y.val ∈ frontier X.carrier := by
      rw [x.boundary, mem_frontier_iff_notMem_interior (point e.hom y).property,
        mem_frontier_iff_notMem_interior y.property, interior_iff_of_iso]
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (hf _).mp ⟨z,congrArg Subtype.val (he z).symm⟩
    · intro hy
      let w : X.carrier := ⟨y,hk.isClosed.frontier_subset hy⟩
      obtain ⟨z,hz⟩ := (hf w).mpr hy
      exact ⟨z,congrArg Subtype.val ((homeomorph e).injective
        ((he z).trans (Subtype.ext hz)))⟩

namespace LocalTimeTranslations

variable {N : sources.XManifold} {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]
    [CompactSpace SpatialFactor]
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate) {t : ℝ}
  (ht : 0 < t) (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord)


/-- As for the product interval, the final boundary identification comes first. -/
def localBoundaryMap : germOf (sum translations.extended.zeroSlice translations.extended.zeroSlice) ⟶
    germOf (localCylinderRegion N timeCoordinate t) :=
  (germSumCone translations.extended.compact_zeroSlice translations.extended.compact_zeroSlice).desc
    (translations.zeroSliceComparison.inv ≫ (translations.localFinish ht k).germ)
    (translations.zeroSliceComparison.inv ≫ (germs sources).map (localStart N timeCoordinate ht))

theorem localBoundaryMap_compare :
    translations.localBoundaryMap ht k ≫ (translations.cylinderRegionComparison k).hom =
      (translations.extended.interval ht).boundaryMap := by
  let p := germSumCone translations.extended.compact_zeroSlice translations.extended.compact_zeroSlice
  apply p.ext
  · unfold localBoundaryMap
    erw [← Category.assoc, p.desc_left, Category.assoc, translations.localFinish_compare,
      translations.zeroSliceComparison.inv_hom_id_assoc]
    exact (p.desc_left _ _).symm
  · unfold localBoundaryMap
    erw [← Category.assoc, p.desc_right, Category.assoc, translations.localStart_compare,
      translations.zeroSliceComparison.inv_hom_id_assoc]
    exact (p.desc_right _ _).symm

def localInterval : RegionWithBoundaryMap (sum translations.extended.zeroSlice
    translations.extended.zeroSlice) :=
  (translations.extended.interval ht).onIso (translations.cylinderRegionComparison k)
    (translations.localBoundaryMap ht k) (translations.localBoundaryMap_compare ht k)

theorem localInterval_class :
    (translations.localInterval ht k).ofRegion = translations.extended.lengths ⟨t,ht⟩ :=
  RegionWithBoundaryMap.ofRegion_eq.mpr ⟨translations.cylinderRegionComparison
    k,translations.localBoundaryMap_compare ht k⟩

end LocalTimeTranslations
end Wormholes.Source.SmoothStack

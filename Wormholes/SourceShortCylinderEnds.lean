module

public import Wormholes.SourceTimeAction
public import Wormholes.SourceLocalRecovery
public import Wormholes.SourceLocalZeroSlice
public import Wormholes.GermCollarWidth

/-!
# Both ends of a short cylinder region in the original collar

The concluding boundary identification of a short cylinder region is the given partial time
translation, restricted to the germ along time zero. The zero copy
of the collar in the extended 𝓧-manifold identifies the two cylinder regions and
intertwines both boundary identifications, including the 𝓧-isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.LocalTimeTranslations

open CategoryTheory Set Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {t : ℝ}

local notation "germOf" => Functor.obj (germs sources)

variable (N : sources.XManifold) (timeCoordinate : N.base.TimeCoordinate SpatialFactor)

abbrev localSlice := onSet N (timeCoordinate.coord ⁻¹' Cylinder.zero SpatialFactor)

abbrev localCylinderRegion (t : ℝ) := onSet N (timeCoordinate.coord ⁻¹' Cylinder.region t SpatialFactor)

theorem short_width [CompactSpace SpatialFactor] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord := by
  obtain ⟨ε,hε,h⟩ := uniform_strip (p := fun z => z ∈ range timeCoordinate.coord)
    (fun x => timeCoordinate.embedding.isOpen_range.mem_nhds (timeCoordinate.cover (show (0,x) ∈ Cylinder.zero
      SpatialFactor from rfl)))
  refine ⟨ε,hε,?_⟩
  rintro t ht ⟨s,x⟩ (hs : s ∈ Icc 0 t)
  exact h s ⟨(neg_lt_zero.mpr hε).trans_le hs.1,hs.2.trans_lt ht.2⟩ x

def localStart (ht : 0 < t) : localSlice N timeCoordinate ⟶ localCylinderRegion N timeCoordinate t :=
  enlarge N (by
    intro x hx
    change (timeCoordinate.coord x).1 ∈ Icc 0 t
    rw [show (timeCoordinate.coord x).1 = 0 from hx]
    exact left_mem_Icc.mpr ht.le)

variable {N timeCoordinate} (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)

/-- The partial translation is defined on a neighborhood of every
point of the initial boundary identification when the cylinder region lies in the chart. -/
def localFinish (ht : 0 < t) (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord) :
    Chart N (localSlice N timeCoordinate).carrier (localCylinderRegion N timeCoordinate t) where
  dom := timeCoordinate.domain t
  covers := by
    intro x hx
    apply k (a := timeCoordinate.translate t x)
    change t + (timeCoordinate.coord x).1 ∈ Icc 0 t
    rw [show (timeCoordinate.coord x).1 = 0 from hx, add_zero]
    exact right_mem_Icc.mpr ht.le
  app := translations.translateOnOverlap t
  valid := by
    intro x hx
    change (timeCoordinate.coord ((translations.translateOnOverlap t).base x)).1 ∈ Icc 0 t
    rw [translations.coord]
    change t + (timeCoordinate.coord x.val).1 ∈ Icc 0 t
    rw [show (timeCoordinate.coord x.val).1 = 0 from hx, add_zero]
    exact right_mem_Icc.mpr ht.le

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

abbrev extended := translations.translationRelation.extend timeCoordinate.cover

def zeroSliceComparison : germOf (localSlice N timeCoordinate) ≅ germOf translations.extended.zeroSlice :=
  translations.extended.patchSliceOfBase (translations.translationRelation.leg timeCoordinate.cover 0)
    (timeCoordinate.incl translations.smooth)
    (translations.translationRelation.leg_zero_base timeCoordinate.cover) timeCoordinate.embedding.injective
      timeCoordinate.cover

def cylinderRegionInclusion (t : ℝ) : localCylinderRegion N timeCoordinate t ⟶
    translations.extended.cylinderRegion t where
  arrow := translations.translationRelation.leg timeCoordinate.cover 0
  valid := by
    intro x hx
    change (translations.translationRelation.leg timeCoordinate.cover 0).base x ∈
      (translations.extended.cylinderRegion t).carrier
    erw [translations.translationRelation.leg_zero_base timeCoordinate.cover]
    exact hx

theorem cylinderRegionInclusion_shrink (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord) :
    shrink sources (translations.cylinderRegionInclusion t) := by
  refine ⟨translations.translationRelation.leg_zero_injective timeCoordinate.cover
    timeCoordinate.embedding.injective,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := k hy
  refine ⟨x,hy,?_⟩
  change (translations.translationRelation.leg timeCoordinate.cover 0).base x = timeCoordinate.coord x
  erw [translations.translationRelation.leg_zero_base timeCoordinate.cover]
  rfl

def cylinderRegionComparison (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord) :
    germOf (localCylinderRegion N timeCoordinate t) ≅ germOf (translations.extended.cylinderRegion t) :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (translations.cylinderRegionInclusion_shrink k)

theorem localStart_compare (ht : 0 < t) (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord) :
    (germs sources).map (localStart N timeCoordinate ht) ≫ (translations.cylinderRegionComparison k).hom =
      translations.zeroSliceComparison.hom ≫ translations.extended.start ht := by
  change (germs sources).map _ ≫ (germs sources).map _ = (germs sources).map _ ≫ (germs sources).map _
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map (GermRep.hom_ext
    ((Category.id_comp (translations.translationRelation.leg timeCoordinate.cover 0)).trans (Category.comp_id _).symm))

theorem localFinish_compare (ht : 0 < t) (k : Cylinder.region t SpatialFactor ⊆ range timeCoordinate.coord) :
    (translations.localFinish ht k).germ ≫ (translations.cylinderRegionComparison k).hom =
      translations.zeroSliceComparison.hom ≫ translations.extended.finish ht := by
  let a := translations.localFinish ht k
  let w := localSlice N timeCoordinate
  let _ := shrink_iso _ (w.incl_shrink a.dom a.covers)
  apply (cancel_epi ((germs sources).map (w.incl a.dom))).mp
  rw [← Category.assoc, a.incl_germ]
  change (germs sources).map a.leg ≫ (germs sources).map _ =
    (germs sources).map _ ≫ (germs sources).map _ ≫ (germs sources).map _
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map (GermRep.hom_ext
    (translations.translationRelation.leg_zero_translates timeCoordinate.cover t (enter N (timeCoordinate.domain t))
      (translations.translateOnOverlap t)
      ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩).symm)

end Wormholes.Source.SmoothStack.LocalTimeTranslations

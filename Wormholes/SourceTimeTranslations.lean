module

public import Wormholes.SourceGermFamilyMap
public import Wormholes.GermCylinderRegion

/-!
# An 𝓧-structure invariant under time translations on ℝ × B

In this special case a single 𝓧-manifold N is identified
topologically with ℝ × B. Translation by t acts on N by an
𝓧-isomorphism with inverse translation by −t. The group law holds
also for the identifications of 𝓧-structures. Restrict to [0,t] × B
for t > 0 to obtain the two boundary identifications of a cylinder.
The spatial manifold B can be disconnected or empty.

For the local hypothesis of §3.2.1 used in Theorem 1.1, see
`SourceTimeAction`. No global product is assumed there.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

open Set Filter
open scoped Topology
universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

structure TimeTranslationsOnProduct (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel)
    (SpatialFactor : Type b) [TopologicalSpace SpatialFactor] where
  ambient : sources.XManifold
  coordinates : ambient.base.space ≃ₜ ℝ × SpatialFactor
  timeTranslation : ℝ → (ambient ⟶ ambient)
  coord : ∀ t x, coordinates ((timeTranslation t).base x) = (t + (coordinates x).1, (coordinates x).2)
  zero : timeTranslation 0 = 𝟙 ambient
  comp : ∀ s t, timeTranslation s ≫ timeTranslation t = timeTranslation (t+s)

namespace TimeTranslationsOnProduct
variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

abbrev zeroSlice : sources.GermRep := onSet translations.ambient (translations.coordinates ⁻¹' Cylinder.zero
    SpatialFactor)
abbrev cylinderRegion (t : ℝ) : sources.GermRep := onSet translations.ambient (translations.coordinates ⁻¹'
    Cylinder.region t SpatialFactor)

theorem timeTranslation_injective (s : ℝ) : Function.Injective (translations.timeTranslation s).base.toFun := by
  intro x y h
  have he : translations.coordinates ((translations.timeTranslation s).base x) = translations.coordinates
    ((translations.timeTranslation s).base y) := congrArg translations.coordinates h
  rw [translations.coord,translations.coord,Prod.mk.injEq] at he
  exact translations.coordinates.injective (Prod.ext (add_left_cancel he.1) he.2)

def incomingInclusion (ht : 0 < t) : translations.zeroSlice ⟶ translations.cylinderRegion t :=
  enlarge translations.ambient (by
    intro x h
    change (translations.coordinates x).1 = 0 at h
    change (translations.coordinates x).1 ∈ Icc 0 t
    rw [h]
    exact left_mem_Icc.mpr ht.le)

def outgoingInclusion (ht : 0 < t) : translations.zeroSlice ⟶ translations.cylinderRegion t where
  arrow := translations.timeTranslation t
  valid := by
    intro x h
    change (translations.coordinates x).1 = 0 at h
    change (translations.coordinates ((translations.timeTranslation t).base x)).1 ∈ Icc 0 t
    rw [translations.coord,h,add_zero]
    exact right_mem_Icc.mpr ht.le

def start (ht : 0 < t) : germOf translations.zeroSlice ⟶ germOf (translations.cylinderRegion t) :=
    (germFunctor).map (translations.incomingInclusion ht)
def finish (ht : 0 < t) : germOf translations.zeroSlice ⟶ germOf (translations.cylinderRegion t) :=
    (germFunctor).map (translations.outgoingInclusion ht)

theorem compact_zeroSlice [CompactSpace SpatialFactor] : IsCompact translations.zeroSlice.carrier :=
  translations.coordinates.isCompact_preimage.mpr (Cylinder.isCompact_zero SpatialFactor)

theorem compact_cylinderRegion [CompactSpace SpatialFactor] (t : ℝ) : IsCompact (translations.cylinderRegion
    t).carrier :=
  translations.coordinates.isCompact_preimage.mpr (Cylinder.isCompact_region t SpatialFactor)

theorem start_injective (ht : 0 < t) : Function.Injective (point (translations.start ht)) := by
  intro x y h
  have he := congrArg Subtype.val h
  unfold start at he
  rw [point_map_val,point_map_val] at he
  exact Subtype.ext he

theorem finish_injective (ht : 0 < t) : Function.Injective (point (translations.finish ht)) := by
  intro x y h
  have he := congrArg Subtype.val h
  unfold finish at he
  rw [point_map_val,point_map_val] at he
  exact Subtype.ext (translations.timeTranslation_injective t he)

theorem image_start (ht : 0 < t) : spatialImage (translations.start ht) = translations.zeroSlice.carrier := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    unfold start
    dsimp only
    erw [point_map_val]
    exact z.property
  · exact fun h => ⟨⟨x,h⟩,point_map_val _ _⟩

theorem image_finish (ht : 0 < t) :
    spatialImage (translations.finish ht) = {x | (translations.coordinates x).1 = t} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    unfold finish
    dsimp only
    erw [point_map_val]
    change (translations.coordinates ((translations.timeTranslation t).base z.val)).1 = t
    rw [translations.coord,show (translations.coordinates z.val).1 = 0 from z.property,add_zero]
  · intro hx
    let z := translations.coordinates.symm (0,(translations.coordinates x).2)
    have hz : translations.coordinates z = (0,(translations.coordinates x).2) :=
      translations.coordinates.apply_symm_apply _
    refine ⟨⟨z,congrArg Prod.fst hz⟩,?_⟩
    unfold finish
    dsimp only
    erw [point_map_val]
    apply translations.coordinates.injective
    change translations.coordinates ((translations.timeTranslation t).base z) = translations.coordinates x
    rw [translations.coord,hz]
    exact Prod.ext (by simpa using (show (translations.coordinates x).1 = t from hx).symm) rfl

end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceTimeTranslationsSides
public import Wormholes.SourceGermFamilyEmbedded
public import Wormholes.SourceBoundaryMaps

/-!
# The copy of B at time zero in ℝ × B

For a chosen product with time translations, a `CylinderModel`
identifies the germ of spacetime along B with the germ at time
zero and preserves the arrow of time. Restriction to [0,β]
with this identification gives C_B(β).

This is an auxiliary construction using translations defined on
the entire product. Theorem 1.1 uses the local translations on
a representative of the germ and glues short cylinders instead.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

/-- The product with translations, a disjoint union of the
components of B, and an isomorphism of germs identifying its
two sides with increasing and decreasing time, respectively. -/
structure CylinderModel (sliceFunctor : Component ⥤ Slice sources boundaryModel) (B : Boundary.{w} Component)
    (SpatialFactor : Type b)
    [TopologicalSpace SpatialFactor] where
  translations : TimeTranslationsOnProduct sources SpatialFactor
  boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)
  zeroSliceIdentification : germOf boundaryUnion.apex.germRep ≅ germOf translations.zeroSlice
  future : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.future (translations.coordinates
    ⁻¹' (Cylinder.sides SpatialFactor).future)
  past : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.past (translations.coordinates ⁻¹'
    (Cylinder.sides SpatialFactor).past)

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

/-- Restrict a map on the germ of spacetime along the zero slice to
each component of B. -/
def boundaryMaps (g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) : BoundaryMaps sliceFunctor B X :=
  fun i => cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom ≫ g

theorem desc_boundaryMaps (g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) :
    cylinderModel.boundaryUnion.desc (cylinderModel.boundaryMaps g) = cylinderModel.zeroSliceIdentification.hom
      ≫ g :=
  cylinderModel.boundaryUnion.ext fun i => cylinderModel.boundaryUnion.leg_desc _ i

theorem boundaryImage_boundaryMaps (g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) :
    boundaryImage (cylinderModel.boundaryMaps g) = spatialImage g := by
  have h : spatialImage (cylinderModel.boundaryUnion.desc (cylinderModel.boundaryMaps g)) =
    boundaryImage (cylinderModel.boundaryMaps g) :=
    cylinderModel.boundaryUnion.image_desc (cylinderModel.boundaryMaps g)
  rw [← h,cylinderModel.desc_boundaryMaps,spatialImage_pre_iso]

theorem boundaryMaps_injective {g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
    (h : Function.Injective (point g)) : Embedded (cylinderModel.boundaryMaps g) := by
  have hi : Function.Injective (point (cylinderModel.zeroSliceIdentification.hom ≫ g)) := by
    intro x y he
    rw [point_comp,point_comp] at he
    exact (homeomorph cylinderModel.zeroSliceIdentification).injective (h he)
  refine ⟨?_,fun _ _ hij => disjoint_post hi (cylinderModel.boundaryUnion.leg_disjoint hij)⟩
  intro i x y e
  unfold boundaryMaps at e
  rw [point_comp (cylinderModel.boundaryUnion.leg i),point_comp (cylinderModel.boundaryUnion.leg i)] at e
  exact cylinderModel.boundaryUnion.leg_injective i (hi e)

theorem boundaryMaps_incoming {g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
    (h : OmitsSide g (cylinderModel.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).past))
      (i : B.Index) :
    OmitsSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (cylinderModel.boundaryMaps g i)
      (boundaryComponents sliceFunctor B i).sides.past :=
  (cylinderModel.boundaryUnion.past _).mp (h.pre cylinderModel.past) i

theorem boundaryMaps_outgoing {g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
    (h : OmitsSide g (cylinderModel.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future))
      (i : B.Index) :
    OmitsSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (cylinderModel.boundaryMaps g i)
      (boundaryComponents sliceFunctor B i).sides.future :=
  (cylinderModel.boundaryUnion.future _).mp (h.pre cylinderModel.future) i

theorem boundaryIdentifications [CompactSpace SpatialFactor] (ht : 0 < t) :
    BoundaryIdentifications (cylinderModel.boundaryMaps (cylinderModel.translations.start ht))
      (cylinderModel.boundaryMaps (cylinderModel.translations.finish ht)) := by
  refine ⟨cylinderModel.translations.compact_cylinderRegion t,cylinderModel.boundaryMaps_injective
    (cylinderModel.translations.start_injective ht),
    cylinderModel.boundaryMaps_injective (cylinderModel.translations.finish_injective
      ht),cylinderModel.boundaryMaps_incoming (cylinderModel.translations.start_omits ht),
    cylinderModel.boundaryMaps_outgoing (cylinderModel.translations.finish_omits ht),?_,?_⟩
  · rw [cylinderModel.boundaryImage_boundaryMaps,cylinderModel.boundaryImage_boundaryMaps]
    exact cylinderModel.translations.separate ht
  · rw [cylinderModel.boundaryImage_boundaryMaps,cylinderModel.boundaryImage_boundaryMaps]
    exact cylinderModel.translations.boundary ht

/-- The map of germs on the entire zero slice determined by the
maps on its connected components. -/
def zeroSliceMap (a : BoundaryMaps sliceFunctor B X) : germOf cylinderModel.translations.zeroSlice ⟶
    germOf X := cylinderModel.zeroSliceIdentification.inv ≫ cylinderModel.boundaryUnion.desc a

theorem boundaryMaps_zeroSliceMap (a : BoundaryMaps sliceFunctor B X) : cylinderModel.boundaryMaps
    (cylinderModel.zeroSliceMap a) = a := by
  funext i
  unfold boundaryMaps zeroSliceMap
  rw [cylinderModel.zeroSliceIdentification.hom_inv_id_assoc,cylinderModel.boundaryUnion.leg_desc]

theorem zeroSliceMap_injective {a : BoundaryMaps sliceFunctor B X} (h : Embedded a) :
    Function.Injective (point (cylinderModel.zeroSliceMap a)) := by
  intro x y e
  unfold zeroSliceMap at e
  rw [point_comp,point_comp] at e
  exact (homeomorph cylinderModel.zeroSliceIdentification).symm.injective
    (cylinderModel.boundaryUnion.injective_desc a h.inj h.disjoint e)

theorem zeroSliceMap_omits {a : BoundaryMaps sliceFunctor B X}
    (h : ∀ i, OmitsSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (a i)
      (boundaryComponents sliceFunctor B i).sides.future) :
    OmitsSide (cylinderModel.zeroSliceMap a) (cylinderModel.translations.coordinates ⁻¹' (Cylinder.sides
      SpatialFactor).future) :=
  (cylinderModel.boundaryUnion.future_desc a h).pre cylinderModel.future.symm

theorem image_zeroSliceMap (a : BoundaryMaps sliceFunctor B X) : spatialImage (cylinderModel.zeroSliceMap a) =
    boundaryImage a :=
  (cylinderModel.boundaryImage_boundaryMaps _).symm.trans (congrArg boundaryImage
    (cylinderModel.boundaryMaps_zeroSliceMap a))

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

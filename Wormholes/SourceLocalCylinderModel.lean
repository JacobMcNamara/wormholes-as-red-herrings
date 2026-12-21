module

public import Wormholes.SourceLocalRecovery
public import Wormholes.SourceLocalZeroSlice
public import Wormholes.SourceCylinderModelAtZero

/-!
# Identifying B with the slice at time zero in a neighborhood

The local translations and the identification at zero suffice to
construct a `CylinderModel`. Descent extends the 𝓧-structure to
the product. The original neighborhood identifies the germs
at zero, with the same arrow of time.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Germ Outward Outward.ComponentMaps

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B : Boundary.{w} Component}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

structure LocalCylinderModel (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (B : Boundary.{w} Component) (SpatialFactor : Type b)
    [TopologicalSpace SpatialFactor] where
  modelSpacetime : Spacetime.{u} smoothModel
  timeCoordinate : modelSpacetime.ProductTimeCoordinate SpatialFactor
  ambient : sources.XManifold
  modelInclusion : ambient.base ⟶ modelSpacetime
  hi : Function.Injective modelInclusion.toFun
  cover : timeCoordinate.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range modelInclusion.toFun
  translationRelation : TranslationRelation (sources := sources) timeCoordinate ambient modelInclusion
  boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)
  zeroSliceIdentification : germOf boundaryUnion.apex.germRep ≅ germOf (onSet ambient
    ((timeCoordinate.coordinates ∘ modelInclusion.toFun) ⁻¹' Cylinder.zero SpatialFactor))
  future : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.future ((timeCoordinate.coordinates
    ∘ modelInclusion.toFun) ⁻¹' (Cylinder.sides SpatialFactor).future)
  past : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.past ((timeCoordinate.coordinates
    ∘ modelInclusion.toFun) ⁻¹' (Cylinder.sides SpatialFactor).past)

namespace LocalCylinderModel

variable (cylinderModel : LocalCylinderModel sliceFunctor B SpatialFactor)

abbrev zeroSlice : sources.GermRep := onSet cylinderModel.ambient ((cylinderModel.timeCoordinate.coordinates
    ∘ cylinderModel.modelInclusion.toFun) ⁻¹' Cylinder.zero SpatialFactor)

def zeroSliceIso : germOf cylinderModel.zeroSlice ≅ germOf (cylinderModel.translationRelation.extend
    cylinderModel.cover).zeroSlice :=
  (cylinderModel.translationRelation.extend cylinderModel.cover).patchSliceOfBase
    (cylinderModel.translationRelation.leg cylinderModel.cover 0) cylinderModel.modelInclusion
    (cylinderModel.translationRelation.leg_zero_base cylinderModel.cover) cylinderModel.hi cylinderModel.cover

theorem zeroSliceIso_carries (side : Set cylinderModel.modelSpacetime.space) :
    CarriesSide cylinderModel.zeroSliceIso.hom (cylinderModel.modelInclusion.toFun ⁻¹' side) side :=
  (cylinderModel.translationRelation.extend cylinderModel.cover).patchSliceOfBase_carries
    (cylinderModel.translationRelation.leg cylinderModel.cover 0) cylinderModel.modelInclusion
    (cylinderModel.translationRelation.leg_zero_base cylinderModel.cover) cylinderModel.hi cylinderModel.cover
      side

theorem zeroSliceIso_point (x : cylinderModel.zeroSlice.carrier) :
    (point cylinderModel.zeroSliceIso.hom x).val = cylinderModel.modelInclusion x.val :=
  (cylinderModel.translationRelation.extend cylinderModel.cover).patchSliceOfBase_point
    (cylinderModel.translationRelation.leg cylinderModel.cover 0) cylinderModel.modelInclusion
    (cylinderModel.translationRelation.leg_zero_base cylinderModel.cover) cylinderModel.hi cylinderModel.cover x

def extend : CylinderModel sliceFunctor B SpatialFactor where
  translations := cylinderModel.translationRelation.extend cylinderModel.cover
  boundaryUnion := cylinderModel.boundaryUnion
  zeroSliceIdentification := cylinderModel.zeroSliceIdentification ≪≫ cylinderModel.zeroSliceIso
  future := cylinderModel.future.comp (cylinderModel.zeroSliceIso_carries
    (cylinderModel.timeCoordinate.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future))
  past := cylinderModel.past.comp (cylinderModel.zeroSliceIso_carries (cylinderModel.timeCoordinate.coordinates
    ⁻¹' (Cylinder.sides SpatialFactor).past))

def origin : ComponentMaps (componentGerm) B (germOf cylinderModel.zeroSlice) := fun i =>
    cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom

theorem extend_origin : cylinderModel.extend.origin = post (componentGerm) cylinderModel.origin
    cylinderModel.zeroSliceIso.hom := by
  funext i
  exact (Category.assoc (cylinderModel.boundaryUnion.leg i) cylinderModel.zeroSliceIdentification.hom
    cylinderModel.zeroSliceIso.hom).symm

theorem origin_post {X : sources.GermRep} (f : germOf cylinderModel.extend.translations.zeroSlice ⟶ germOf X) :
    post (componentGerm) cylinderModel.origin (cylinderModel.zeroSliceIso.hom ≫ f) =
      cylinderModel.extend.boundaryMaps f := by
  erw [post_comp, ← cylinderModel.extend_origin, cylinderModel.extend.origin_post]

end LocalCylinderModel

end Wormholes.Source.SmoothStack.GermRep.Bordism

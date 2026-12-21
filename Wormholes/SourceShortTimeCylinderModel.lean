module

public import Wormholes.SourceTimeLiftsBand
public import Wormholes.SourceLocalRefine

/-!
# Extending small time translations to a product with identified initial slice

Restricting to a band of positive radius retains every point of
the slice at time zero. The induced isomorphism of the slice preserves both
sides and identifies the two families of identifications at time zero.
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

structure ShortTimeCylinderModel (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (B : Boundary.{w} Component) (SpatialFactor : Type b)
    [TopologicalSpace SpatialFactor] where
  modelSpacetime : Spacetime.{u} smoothModel
  timeCoordinate : modelSpacetime.ProductTimeCoordinate SpatialFactor
  ambient : sources.XManifold
  modelInclusion : ambient.base ⟶ modelSpacetime
  hi : Function.Injective modelInclusion.toFun
  cover : timeCoordinate.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range modelInclusion.toFun
  ε : ℝ
  translationLifts : TimeTranslationLifts (sources := sources) timeCoordinate ambient modelInclusion hi ε
  boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)
  zeroSliceIdentification : germOf boundaryUnion.apex.germRep ≅ germOf (onSet ambient
    ((timeCoordinate.coordinates ∘ modelInclusion.toFun) ⁻¹' Cylinder.zero SpatialFactor))
  future : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.future ((timeCoordinate.coordinates
    ∘ modelInclusion.toFun) ⁻¹' (Cylinder.sides SpatialFactor).future)
  past : CarriesSide zeroSliceIdentification.hom boundaryUnion.apex.sides.past ((timeCoordinate.coordinates
    ∘ modelInclusion.toFun) ⁻¹' (Cylinder.sides SpatialFactor).past)

namespace ShortTimeCylinderModel

variable (shortTimeModel : ShortTimeCylinderModel sliceFunctor B SpatialFactor)

abbrev zeroSlice : sources.GermRep := onSet shortTimeModel.ambient ((shortTimeModel.timeCoordinate.coordinates
    ∘ shortTimeModel.modelInclusion.toFun) ⁻¹' Cylinder.zero SpatialFactor)

def origin : ComponentMaps (componentGerm) B (germOf shortTimeModel.zeroSlice) := fun i =>
    shortTimeModel.boundaryUnion.leg i ≫ shortTimeModel.zeroSliceIdentification.hom

abbrev smallerSlice (r : ℝ) : sources.GermRep :=
  onSet (part shortTimeModel.ambient (shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion r))
    ((enter shortTimeModel.ambient (shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion
    r)).base.toFun ⁻¹' shortTimeModel.zeroSlice.carrier)

def smaller (r : ℝ) : shortTimeModel.smallerSlice r ⟶ shortTimeModel.zeroSlice :=
  ⟨enter shortTimeModel.ambient (shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion r),fun _
    hx => hx⟩

variable {r : ℝ} (hr : 0 < r)

include hr in
theorem smaller_shrink : shrink sources (shortTimeModel.smaller r) := by
  refine ⟨Subtype.val_injective,?_⟩
  intro x hx
  have hu : x ∈ shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion r := by
    change |(shortTimeModel.timeCoordinate.coordinates (shortTimeModel.modelInclusion x)).1| < r
    rw [show (shortTimeModel.timeCoordinate.coordinates (shortTimeModel.modelInclusion x)).1 =
      0 from hx,abs_zero]
    exact hr
  exact ⟨⟨x,hu⟩,hx,rfl⟩

def smallerIso : germOf (shortTimeModel.smallerSlice r) ≅ germOf shortTimeModel.zeroSlice :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (shortTimeModel.smaller_shrink hr)

theorem smaller_side (s : Set shortTimeModel.ambient.base.space) :
    CarriesSide (shortTimeModel.smallerIso hr).hom ((enter shortTimeModel.ambient
      (shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion r)).base.toFun ⁻¹' s) s :=
  ⟨_,𝟙 _,(shrink sources).id_mem _,shortTimeModel.smaller r,
    by rw [(germs sources).map_id,Category.id_comp]; rfl,fun _ => Iff.rfl⟩

variable (hε : r + r ≤ shortTimeModel.ε)

def cylinderModel : LocalCylinderModel sliceFunctor B SpatialFactor where
  modelSpacetime := shortTimeModel.modelSpacetime
  timeCoordinate := shortTimeModel.timeCoordinate
  ambient := part shortTimeModel.ambient (shortTimeModel.timeCoordinate.band shortTimeModel.modelInclusion r)
  modelInclusion := (enter shortTimeModel.ambient (shortTimeModel.timeCoordinate.band
    shortTimeModel.modelInclusion r)).base ≫ shortTimeModel.modelInclusion
  hi := shortTimeModel.hi.comp Subtype.val_injective
  cover := shortTimeModel.timeCoordinate.band_cover shortTimeModel.modelInclusion hr shortTimeModel.cover
  translationRelation := shortTimeModel.translationLifts.translationsOnBand hr hε
  boundaryUnion := shortTimeModel.boundaryUnion
  zeroSliceIdentification := shortTimeModel.zeroSliceIdentification ≪≫ (shortTimeModel.smallerIso hr).symm
  future := shortTimeModel.future.comp (shortTimeModel.smaller_side hr _).symm
  past := shortTimeModel.past.comp (shortTimeModel.smaller_side hr _).symm

theorem cylinderModel_origin :
    post (componentGerm) (shortTimeModel.cylinderModel hr hε).origin (shortTimeModel.smallerIso hr).hom =
      shortTimeModel.origin := by
  funext i
  change (shortTimeModel.boundaryUnion.leg i ≫ shortTimeModel.zeroSliceIdentification.hom ≫
    (shortTimeModel.smallerIso hr).inv) ≫
    (shortTimeModel.smallerIso hr).hom = shortTimeModel.boundaryUnion.leg i ≫
      shortTimeModel.zeroSliceIdentification.hom
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end ShortTimeCylinderModel

end Wormholes.Source.SmoothStack.GermRep.Bordism

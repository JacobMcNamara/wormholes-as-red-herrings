module

public import Wormholes.SourceCylinderModelCylinder

/-!
# Both boundary identifications come from the one at time zero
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
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

def origin : ComponentMaps (componentGerm) B (germOf cylinderModel.translations.zeroSlice) := fun i =>
    cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom

theorem origin_post (f : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) :
    post (componentGerm) cylinderModel.origin f = cylinderModel.boundaryMaps f := by
  funext i
  exact Category.assoc _ _ _

theorem origin_boundary {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
    (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) [CompactSpace SpatialFactor] (ht : 0 < t) :
    (outgoingRegions sliceFunctor).realization.Represents forgetArrow (cylinderModel.cylinder o ht)
      (post (componentGerm) cylinderModel.origin (cylinderModel.translations.start ht))
        (post (componentGerm) cylinderModel.origin (cylinderModel.translations.finish ht)) := by
  rw [cylinderModel.origin_post,cylinderModel.origin_post]
  exact cylinderModel.cylinder_boundary o ht

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

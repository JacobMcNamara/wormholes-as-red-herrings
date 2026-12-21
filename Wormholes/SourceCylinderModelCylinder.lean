module

public import Wormholes.SourceCylinderModelComposition
public import Wormholes.SourceTimeTranslationsAdd

/-!
# The semigroup law for cylinder bordisms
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

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) [CompactSpace SpatialFactor]

def cylinder (ht : 0 < t) : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData B B :=
  (exists_bordism o (cylinderModel.boundaryIdentifications ht)).choose

theorem cylinder_boundary (ht : 0 < t) :
    (outgoingRegions sliceFunctor).realization.Represents forgetArrow (cylinderModel.cylinder o ht)
      (M := germOf (cylinderModel.translations.cylinderRegion t))
      (cylinderModel.boundaryMaps (cylinderModel.translations.start ht)) (cylinderModel.boundaryMaps
        (cylinderModel.translations.finish ht)) :=
  (exists_bordism o (cylinderModel.boundaryIdentifications ht)).choose_spec

theorem cylinder_add [LocallyCompactSpace ModelSpace] (hs : 0 < s) (ht : 0 < t) :
    Realization.ClosedUnderGluing.compose (closed_under_gluing o)
      (cylinderModel.cylinder o ht) (cylinderModel.cylinder o hs) = cylinderModel.cylinder o
        (add_pos hs ht) := by
  apply cylinderModel.compose_eq o (cylinderModel.translations.add_pushout hs ht)
    (cylinderModel.cylinder_boundary o hs) (cylinderModel.cylinder_boundary o ht)
  erw [cylinderModel.boundaryMaps_post,cylinderModel.boundaryMaps_post,cylinderModel.translations.start_left,cylinderModel.translations.finish_right]
  exact cylinderModel.cylinder_boundary o _

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SourceTimeTranslationsPair
public import Wormholes.SourceGermCatalogueUnion
public import Wormholes.SpatialUnionEquivalence

/-!
# Disjoint union of cylinders using the identifications at time zero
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
variable (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

universe b' b''
variable {P' : Type b'} {P'' : Type b''} [TopologicalSpace P'] [TopologicalSpace P'']
  (cylinderModel₂ : CylinderModel sliceFunctor D P') (cylinderModel₃ : CylinderModel sliceFunctor (B.sum D) P'')

def CompatiblePair (j : cylinderModel₁.translations.Pair cylinderModel₂.translations
    cylinderModel₃.translations) : Prop :=
  cylinderModel₃.origin = join (componentGerm) (post (componentGerm) cylinderModel₁.origin
    j.leftInclusion.zeroSlice) (post (componentGerm) cylinderModel₂.origin j.rightInclusion.zeroSlice)

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) [CompactSpace SpatialFactor] [CompactSpace P']
    [CompactSpace P'']

theorem cylinder_pair (j : cylinderModel₁.translations.Pair cylinderModel₂.translations
    cylinderModel₃.translations) (hj : cylinderModel₁.CompatiblePair cylinderModel₂ cylinderModel₃ j)
    (ht : 0 < t) :
    cylinderModel₃.cylinder o ht = (Bordism.union sliceFunctor).tensor hermitianData (cylinderModel₁.cylinder
      o ht) (cylinderModel₂.cylinder o ht) := by
  obtain ⟨p,hp⟩ := (unions sliceFunctor).tensor (cylinderModel₁.origin_boundary o ht)
    (cylinderModel₂.origin_boundary o ht)
  symm
  unfold CompatiblePair at hj
  apply hp.iso (cylinderModel₃.origin_boundary o ht) (p.compare (j.cone t))
  · erw [post_join,← post_comp _ p.leftMap,← post_comp _ p.rightMap,
      UnionCone.compare_left,UnionCone.compare_right,hj,post_join]
    erw [← post_comp cylinderModel₁.origin,← post_comp cylinderModel₂.origin,j.leftInclusion.start
      ht,j.rightInclusion.start ht,post_comp cylinderModel₁.origin,post_comp cylinderModel₂.origin]
  · erw [post_join,← post_comp _ p.leftMap,← post_comp _ p.rightMap,
      UnionCone.compare_left,UnionCone.compare_right,hj,post_join]
    erw [← post_comp cylinderModel₁.origin,← post_comp cylinderModel₂.origin,j.leftInclusion.finish
      ht,j.rightInclusion.finish ht,post_comp cylinderModel₁.origin,post_comp cylinderModel₂.origin]

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.SourceLocalBarExtend
public import Wormholes.SourceCylinderModelBar

/-!
# Extending the chosen comparison for conjugation of spatial objects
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

universe b b'
variable {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']

namespace LocalCylinderModel
variable (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
  LocalCylinderModel sliceFunctor D P')
  (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)

namespace BarMap
variable {cylinderModel₁ cylinderModel₂ conjugation} (j : cylinderModel₁.BarMap cylinderModel₂ conjugation
  (AddMonoidHom.id ℝ))

def conjugate : cylinderModel₁.extend.translations.Conjugate cylinderModel₂.extend.translations conjugation where
  conjugateIso := j.iso
  time x := (congrArg Prod.fst (j.coord x)).trans (j.time x)
  intertwinesTranslations t := j.globalMap_timeTranslation t

theorem zeroSlice_conjugate : j.zeroSlice ≫ conjugation.germBar.map cylinderModel₂.zeroSliceIso.hom =
    cylinderModel₁.zeroSliceIso.hom ≫ j.conjugate.zeroSlice.hom :=
  j.zeroSlice_extend j.conjugate.zeroSliceIso.hom rfl

end BarMap

variable (hermitianData : Boundary.HermitianData Component) (eb : hermitianData.bar ⋙ sliceFunctor =
  sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
  (cylinderModel₃ : LocalCylinderModel sliceFunctor ((Boundary.map hermitianData.bar).obj B) P')

def CompatibleBar (j : cylinderModel₃.BarMap cylinderModel₁ conjugation (AddMonoidHom.id ℝ)) : Prop :=
  post (componentGerm) cylinderModel₃.origin j.zeroSlice =
    ComponentMaps.conjugate conjugation.germReflection hermitianData.bar (componentGerm)
      (barComparison sliceFunctor conjugation hermitianData eb) cylinderModel₁.origin

theorem compatibleBar_extend (j : cylinderModel₃.BarMap cylinderModel₁ conjugation (AddMonoidHom.id ℝ))
    (hj : cylinderModel₁.CompatibleBar conjugation hermitianData eb cylinderModel₃ j) :
    cylinderModel₁.extend.CompatibleBar conjugation hermitianData eb cylinderModel₃.extend j.conjugate := by
  unfold CylinderModel.CompatibleBar
  unfold CompatibleBar at hj
  erw [cylinderModel₃.extend_origin,cylinderModel₁.extend_origin,← post_comp cylinderModel₃.origin,←
    j.zeroSlice_conjugate,
    post_comp cylinderModel₃.origin,hj,post_conjugate]
  rfl

end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

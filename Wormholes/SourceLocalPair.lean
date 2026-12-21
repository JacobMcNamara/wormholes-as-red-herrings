module

public import Wormholes.SourceLocalInclusion
public import Wormholes.SourceCylinderModelPair

/-!
# Extending local time translations on a disjoint union
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

open CategoryTheory Set Wormholes.Spatial Germ Outward Outward.ComponentMaps

universe u v h v' u' z k w b b' b''
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B D : Boundary.{w} Component}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {P' : Type b'} [TopologicalSpace P']
  {P'' : Type b''} [TopologicalSpace P'']

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

structure Pair (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    LocalCylinderModel sliceFunctor D P')
    (cylinderModel₃ : LocalCylinderModel sliceFunctor (B.sum D) P'') where
  leftInclusion : cylinderModel₁.Inclusion cylinderModel₃
  rightInclusion : cylinderModel₂.Inclusion cylinderModel₃
  disjoint : Disjoint (range leftInclusion.modelMap.toFun) (range rightInclusion.modelMap.toFun)
  cover : ∀ x, x ∈ range leftInclusion.modelMap.toFun ∨ x ∈ range rightInclusion.modelMap.toFun

def CompatiblePair (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    LocalCylinderModel sliceFunctor D P')
    (cylinderModel₃ : LocalCylinderModel sliceFunctor (B.sum D) P'') (j : cylinderModel₁.Pair cylinderModel₂
      cylinderModel₃) : Prop :=
  cylinderModel₃.origin = join (componentGerm) (post (componentGerm) cylinderModel₁.origin
    j.leftInclusion.zeroSlice) (post (componentGerm) cylinderModel₂.origin j.rightInclusion.zeroSlice)

namespace Pair
variable {cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor} {cylinderModel₂ :
  LocalCylinderModel sliceFunctor D P'}
  {cylinderModel₃ : LocalCylinderModel sliceFunctor (B.sum D) P''} (j : cylinderModel₁.Pair cylinderModel₂
    cylinderModel₃)

def extend : cylinderModel₁.extend.translations.Pair cylinderModel₂.extend.translations
    cylinderModel₃.extend.translations where
  leftInclusion := j.leftInclusion.extend
  rightInclusion := j.rightInclusion.extend
  disjoint := by
    erw [j.leftInclusion.extend_base,j.rightInclusion.extend_base]
    exact j.disjoint
  cover := by
    erw [j.leftInclusion.extend_base,j.rightInclusion.extend_base]
    exact j.cover

theorem compatible (hj : cylinderModel₁.CompatiblePair cylinderModel₂ cylinderModel₃ j) :
    cylinderModel₁.extend.CompatiblePair cylinderModel₂.extend cylinderModel₃.extend j.extend := by
  unfold CompatiblePair at hj
  change cylinderModel₃.extend.origin = join (componentGerm) (post (componentGerm) cylinderModel₁.extend.origin
    j.leftInclusion.extend.zeroSlice)
    (post (componentGerm) cylinderModel₂.extend.origin j.rightInclusion.extend.zeroSlice)
  erw [cylinderModel₃.extend_origin,cylinderModel₁.extend_origin,cylinderModel₂.extend_origin,hj,post_join,
    ← post_comp cylinderModel₁.origin, ← post_comp cylinderModel₂.origin, j.leftInclusion.zeroSlice_extend,
      j.rightInclusion.zeroSlice_extend,
    post_comp cylinderModel₁.origin, post_comp cylinderModel₂.origin]
  rfl

end Pair
end Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

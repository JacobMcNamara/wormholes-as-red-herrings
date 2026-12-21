module

public import Wormholes.SourceLocalRefine
public import Wormholes.SourceCylinderModelCompare

/-!
# The cylinder class depends only on the germ of the time translations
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

variable (cylinderModel₃ : LocalCylinderModel sliceFunctor B P') (j : cylinderModel₁.Inclusion cylinderModel₃)

theorem extend_origin_eq (hj : post (componentGerm) cylinderModel₁.origin j.zeroSlice = cylinderModel₃.origin) :
    post (componentGerm) cylinderModel₁.extend.origin j.extend.zeroSlice = cylinderModel₃.extend.origin := by
  erw [cylinderModel₁.extend_origin,cylinderModel₃.extend_origin,← post_comp cylinderModel₁.origin,←
    j.zeroSlice_extend,post_comp cylinderModel₁.origin,hj]
  rfl

theorem extend_iso (hj : post (componentGerm) cylinderModel₁.origin j.zeroSlice = cylinderModel₃.origin) :
    IsIso j.extend.app :=
  cylinderModel₁.extend.app_isIso cylinderModel₃.extend j.extend (cylinderModel₁.extend_origin_eq
    cylinderModel₃ j hj)

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  [CompactSpace SpatialFactor] [CompactSpace P'] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {t : ℝ}

theorem cylinder_eq (hj : post (componentGerm) cylinderModel₁.origin j.zeroSlice = cylinderModel₃.origin)
    (ht : 0 < t) :
    cylinderModel₁.extend.cylinder o ht = cylinderModel₃.extend.cylinder o ht :=
  cylinderModel₁.extend.cylinder_eq cylinderModel₃.extend j.extend (cylinderModel₁.extend_origin_eq
    cylinderModel₃ j hj) o ht

variable {N : sources.XManifold} (a : N ⟶ cylinderModel₁.ambient) (ha : Function.Injective a.base.toFun)
  (h : cylinderModel₁.zeroSlice.carrier ⊆ range a.base.toFun)

theorem refine_cylinder (ht : 0 < t) :
    (cylinderModel₁.refine a ha h).extend.cylinder o ht = cylinderModel₁.extend.cylinder o ht :=
  (cylinderModel₁.refine a ha h).cylinder_eq cylinderModel₁ (cylinderModel₁.refinement a ha h) o
    (cylinderModel₁.refine_origin a ha h) ht

universe b''
theorem common_refinement {P'' : Type b''} [TopologicalSpace P''] [CompactSpace P'']
    (cylinderModel₄ : LocalCylinderModel sliceFunctor B P'') (l : cylinderModel₄.Inclusion cylinderModel₁)
      (r : cylinderModel₄.Inclusion cylinderModel₃)
    (hl : post (componentGerm) cylinderModel₄.origin l.zeroSlice = cylinderModel₁.origin)
    (hr : post (componentGerm) cylinderModel₄.origin r.zeroSlice = cylinderModel₃.origin) (ht : 0 < t) :
    cylinderModel₁.extend.cylinder o ht = cylinderModel₃.extend.cylinder o ht :=
  (cylinderModel₄.cylinder_eq cylinderModel₁ l o hl ht).symm.trans (cylinderModel₄.cylinder_eq cylinderModel₃
    r o hr ht)

end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

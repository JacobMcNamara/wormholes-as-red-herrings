module

public import Wormholes.SourceLocalInclusion

/-!
# Restriction to a smaller neighborhood with time translations

Every open embedding of 𝓧-manifolds covering the slice induces a new
presentation on the smaller domain, with the same time-zero boundary identification.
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

universe b b'
variable {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']

namespace LocalCylinderModel
variable (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
  LocalCylinderModel sliceFunctor D P')

variable {N : sources.XManifold} (a : N ⟶ cylinderModel₁.ambient) (ha : Function.Injective a.base.toFun)
  (h : cylinderModel₁.zeroSlice.carrier ⊆ range a.base.toFun)

def smaller : onSet N (a.base.toFun ⁻¹' cylinderModel₁.zeroSlice.carrier) ⟶ cylinderModel₁.zeroSlice :=
  ⟨a,fun _ hx => hx⟩

include ha h in
theorem smaller_shrink : shrink sources (cylinderModel₁.smaller a) := by
  refine ⟨ha,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := h hx
  exact ⟨y,hx,rfl⟩

def smallerIso : germOf (onSet N (a.base.toFun ⁻¹' cylinderModel₁.zeroSlice.carrier)) ≅ germOf
    cylinderModel₁.zeroSlice :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (cylinderModel₁.smaller_shrink a ha h)

theorem smaller_side (s : Set cylinderModel₁.ambient.base.space) :
    CarriesSide (cylinderModel₁.smallerIso a ha h).hom (a.base.toFun ⁻¹' s) s :=
  ⟨_,𝟙 _,(shrink sources).id_mem _,cylinderModel₁.smaller a,
    by rw [(germs sources).map_id,Category.id_comp]; rfl,fun _ => Iff.rfl⟩

def refine : LocalCylinderModel sliceFunctor B SpatialFactor where
  modelSpacetime := cylinderModel₁.modelSpacetime
  timeCoordinate := cylinderModel₁.timeCoordinate
  ambient := N
  modelInclusion := a.base ≫ cylinderModel₁.modelInclusion
  hi := cylinderModel₁.hi.comp ha
  cover := by
    intro x hx
    obtain ⟨y,rfl⟩ := cylinderModel₁.cover hx
    obtain ⟨z,rfl⟩ := h (show y ∈ cylinderModel₁.zeroSlice.carrier from hx)
    exact ⟨z,rfl⟩
  translationRelation := cylinderModel₁.translationRelation.restrict a
  boundaryUnion := cylinderModel₁.boundaryUnion
  zeroSliceIdentification := cylinderModel₁.zeroSliceIdentification ≪≫ (cylinderModel₁.smallerIso a ha h).symm
  future := cylinderModel₁.future.comp (cylinderModel₁.smaller_side a ha h _).symm
  past := cylinderModel₁.past.comp (cylinderModel₁.smaller_side a ha h _).symm

def refinement : (cylinderModel₁.refine a ha h).Inclusion cylinderModel₁ where
  modelMap := 𝟙 _
  injective := Function.injective_id
  time _ := rfl
  comm _ := (Category.comp_id _).trans (Category.id_comp _).symm
  ambientMap := a
  base := rfl
  intertwinesTranslations u := u

theorem refine_origin :
    post (componentGerm) (cylinderModel₁.refine a ha h).origin (cylinderModel₁.refinement a ha h).zeroSlice =
      cylinderModel₁.origin := by
  funext i
  change (cylinderModel₁.boundaryUnion.leg i ≫ cylinderModel₁.zeroSliceIdentification.hom ≫
    (cylinderModel₁.smallerIso a ha h).inv) ≫
    (cylinderModel₁.smallerIso a ha h).hom = cylinderModel₁.boundaryUnion.leg i ≫
      cylinderModel₁.zeroSliceIdentification.hom
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end LocalCylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep

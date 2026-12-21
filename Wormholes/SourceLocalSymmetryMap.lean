module

public import Wormholes.SourceLocalSymmetry
public import Wormholes.SourceLocalBarExtend
public import Wormholes.SourceGermBarPoints

/-!
# A map of germs intertwining the local time translations determines the product map

An equivariant 𝓧-preserving local diffeomorphism of patches need only be invertible as a
germ along the zero slice. Its underlying change of product coordinates
and the global comparison are then forced.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

open CategoryTheory Set Wormholes.Spatial Germ

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Component : Type z} [Groupoid.{k} Component]
  {boundaryModel : Set ModelSpace} {sliceFunctor : Component ⥤ Slice sources boundaryModel}
    {B D : Boundary.{w} Component}
  {SpatialFactor : Type b} {Q : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    LocalCylinderModel sliceFunctor D Q) (conjugation : sources.Conjugation)
  (f : cylinderModel₁.zeroSlice ⟶ conjugation.barGermRep.obj cylinderModel₂.zeroSlice)


theorem zero_bijOn [IsIso ((germs sources).map f)] :
    BijOn (f.arrow.base ≫ eqToHom (conjugation.base cylinderModel₂.ambient) ≫
      cylinderModel₂.modelInclusion).toFun cylinderModel₁.zeroSlice.carrier
      (cylinderModel₂.timeCoordinate.coordinates ⁻¹' Cylinder.zero Q) := by
  let e := (homeomorph (asIso ((germs sources).map f))).trans (conjugation.subsetHomeo cylinderModel₂.zeroSlice)
  have he (x : cylinderModel₁.zeroSlice.carrier) :
      (e x).val = (f.arrow.base ≫ eqToHom (conjugation.base cylinderModel₂.ambient)).toFun x.val := by
    change conjugation.baseHomeo cylinderModel₂.zeroSlice (point ((germs sources).map f) x).val = _
    rw [point_map_val]
    rfl
  refine ⟨fun x hx => f.valid hx,?_,?_⟩
  · intro x hx y hy hxy
    have eq : e ⟨x,hx⟩ = e ⟨y,hy⟩ := by
      apply Subtype.ext
      rw [he,he]
      exact cylinderModel₂.hi hxy
    exact congrArg Subtype.val (e.injective eq)
  · intro y hy
    obtain ⟨z,rfl⟩ := cylinderModel₂.cover hy
    obtain ⟨x,hx⟩ := e.surjective (⟨z,hy⟩ : cylinderModel₂.zeroSlice.carrier)
    exact ⟨x.val,x.property,congrArg cylinderModel₂.modelInclusion.toFun ((he x).symm.trans
      (congrArg Subtype.val hx))⟩

theorem barMap_of_preserves [IsIso ((germs sources).map f)] (σ : ℝ →+ ℝ)
    (hs : Function.Bijective σ) (hf : cylinderModel₁.translationRelation.Preserves
      cylinderModel₂.translationRelation conjugation σ f.arrow) :
    ∃ j : cylinderModel₁.BarMap cylinderModel₂ conjugation σ, j.localSlice = f := by
  obtain ⟨m,hm,ht,hc⟩ := cylinderModel₁.timeCoordinate.exists_iso cylinderModel₂.timeCoordinate
    cylinderModel₁.modelInclusion _ σ cylinderModel₁.cover (cylinderModel₁.zero_bijOn cylinderModel₂
    conjugation f)
    (cylinderModel₁.translationRelation.equivariantOn cylinderModel₂.translationRelation conjugation σ f.arrow
      cylinderModel₁.hi hf) hs
  exact ⟨⟨m,ht,hc,f.arrow,hm.symm,hf⟩,hom_ext rfl⟩

end Wormholes.Source.SmoothStack.GermRep.Bordism.LocalCylinderModel

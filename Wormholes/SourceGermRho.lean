module

public import Wormholes.SourceCylinderModelDagger
public import Wormholes.SourceTimeTranslationsFixed

/-!
# The Hermitian structure ρ_B on the germ of spacetime

Formula (3.17) uses ρ_B : B ⟶ B̄^∨. On forgetting the arrow of time,
identify the underlying germ of B̄ with the conjugate germ of B.
The resulting 𝓧-isomorphism is `rhoGerm`. The last two results
relate it to a reflection of a product with time translations and prove that
such a reflection fixes B pointwise.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
namespace Bordism
universe z k w

section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

open Wormholes.Spatial Outward Outward.ComponentMaps Set

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb

def rhoGerm (i : Component) :
    germOf (sliceFunctor.obj i).germRep ⟶ conjugation.germBar.obj (germOf (sliceFunctor.obj i).germRep) :=
  (componentGerm).map (hermitianData.rho.hom.app i) ≫ (forgetTimeArrow).underlyingIso.hom.app
    (hermitianData.bar.obj i) ≫ (conjugationComparison).hom.app i

theorem daggerLeg_component (a : ComponentMaps (componentGerm) B (germOf X)) (i : B.Index) :
    daggerLeg (forgetTimeArrow) conjugation.germReflection (conjugationComparison) a i =
      rhoGerm conjugation hermitianData eb et (B.piece i) ≫ conjugation.germBar.map (a i) := by
  unfold daggerLeg
  rw [rho_family]
  unfold rhoGerm
  erw [Category.assoc,Category.assoc]
  rfl

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

open Wormholes.Spatial Outward Outward.ComponentMaps Set

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] (cylinderModel :
  CylinderModel sliceFunctor B SpatialFactor)

theorem CylinderModel.hermitian_iff (j : cylinderModel.translations.Reflect conjugation) :
    cylinderModel.Hermitian conjugation hermitianData eb et j ↔
      ∀ i : B.Index, cylinderModel.origin i ≫ j.zeroSlice.hom =
        rhoGerm conjugation hermitianData eb et (B.piece i) ≫ conjugation.germBar.map (cylinderModel.origin
          i) := by
  unfold CylinderModel.Hermitian
  constructor
  · intro h i
    exact (congrFun h i).trans (daggerLeg_component conjugation hermitianData eb et cylinderModel.origin i)
  · intro h
    exact funext fun i => (h i).trans (daggerLeg_component conjugation hermitianData eb et cylinderModel.origin
      i).symm

theorem CylinderModel.rho_fixed (j : cylinderModel.translations.Reflect conjugation)
    (hj : cylinderModel.Hermitian conjugation hermitianData eb et j)
    (i : B.Index) (x : (boundaryComponents sliceFunctor B i).germRep.carrier) :
    conjugation.subsetHomeo (boundaryComponents sliceFunctor B i).germRep
      (point (Y := conjugation.barGermRep.obj (boundaryComponents sliceFunctor B i).germRep)
        (rhoGerm conjugation hermitianData eb et (B.piece i)) x) = x := by
  have he := (cylinderModel.hermitian_iff conjugation hermitianData eb et j).mp hj i
  let f : germOf (boundaryComponents sliceFunctor B i).germRep ⟶ germOf cylinderModel.translations.zeroSlice :=
    cylinderModel.origin i
  have hi : Function.Injective (point f) := by
    intro x y h
    change point (cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom) x =
      point (cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom) y at h
    rw [point_comp,point_comp] at h
    exact cylinderModel.boundaryUnion.leg_injective i ((homeomorph
      cylinderModel.zeroSliceIdentification).injective h)
  apply hi
  erw [← conjugation.bar_point f,← point_comp,← he,point_comp,j.fixes]

end Bordism

end Wormholes.Source.SmoothStack.GermRep

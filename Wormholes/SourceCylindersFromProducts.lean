module

public import Wormholes.SourceCylinderModels
public import Wormholes.SourceGermAssembly

/-!
# The cylinder system of the geometric assembly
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
universe b
variable {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}
namespace CylinderModels
variable (cylinderModels : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)

local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  (ht : ∀ {B D : Boundary.{w} Component} (x : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData B D),
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso D) x)

local notation "asmb" => assembly sliceFunctor conjugation hermitianData eb et r ht
local notation "model₀" => closedModel sliceFunctor conjugation hermitianData eb et r ht
local notation "glue" => Realization.Assembly.bordismGluing (asmb) (model₀)

def cylinders :
    letI := classStar conjugation
    (glue).bordisms.Cylinders := by
  letI := classStar conjugation
  exact {
    atTime := fun B _ hs => (cylinderModels.model B).cylinder (reversesArrow) hs
    append := by
      intro B s t hs ht'
      refine Eq.trans ?_ ((cylinderModels.model B).cylinder_add (reversesArrow) ht' hs).symm
      have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (e : x = y) :
          (cylinderModels.model B).cylinder (reversesArrow) hx = (cylinderModels.model B).cylinder
            (reversesArrow) hy := by subst y; rfl
      exact h _ _ _ _ (add_comm s t)
    reflect := fun B _ hs =>
      (cylinderModels.model B).cylinder_dagger conjugation hermitianData eb et r (cylinderModels.reflect B)
        (cylinderModels.hermitian B) hs
    union := fun B D _ hs =>
      (cylinderModels.model B).cylinder_pair (cylinderModels.model D) (cylinderModels.model (B.sum D))
        (reversesArrow)
        (cylinderModels.pair B D) (cylinderModels.compatiblePair B D) hs
    cut := fun {D B} f => (cylinderModels.model B).factor (reversesArrow) f
  }

theorem stable :
    letI := classStar conjugation
    (glue).Stable (cylinderModels.cylinders r ht) := by
  let _ := classStar conjugation
  exact fun B _ hs => (cylinderModels.model B).cylinder_bar conjugation hermitianData eb et
    (cylinderModels.model ((Boundary.map hermitianData.bar).obj B)) r (cylinderModels.conjugate B)
      (cylinderModels.compatibleBar B) hs

end CylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

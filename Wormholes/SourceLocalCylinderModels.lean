module

public import Wormholes.SourceLocalReflection
public import Wormholes.SourceLocalConjugation
public import Wormholes.SourceLocalPair
public import Wormholes.SourceCylinderModels

/-!
# Extending local time translations to the product by descent

The charts at time zero have local translations compatible with
the spatial boundary identifications, conjugation, reflection and
disjoint union. Here we extend these data to `CylinderModels` and
prove that the Hermitian structure fixes B pointwise.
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

structure LocalCylinderModels (conjugation : sources.Conjugation) (hermitianData :
    Boundary.HermitianData Component)
    (sliceFunctor : Component ⥤ Slice sources boundaryModel) (eb : hermitianData.bar ⋙ sliceFunctor =
      sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
      boundaryModel) where
  space : Boundary.{w} Component → Type b
  [top : ∀ B, TopologicalSpace (space B)]
  [compact : ∀ B, CompactSpace (space B)]
  patch : ∀ B, LocalCylinderModel sliceFunctor B (space B)
  reflect : ∀ B, (patch B).Reflection conjugation
  hermitian : ∀ B, (patch B).Hermitian conjugation hermitianData eb et (reflect B)
  conjugate : ∀ B, (patch ((Boundary.map hermitianData.bar).obj B)).BarMap (patch B) conjugation
    (AddMonoidHom.id ℝ)
  compatibleBar : ∀ B, (patch B).CompatibleBar conjugation hermitianData eb (patch ((Boundary.map
    hermitianData.bar).obj B))
    (conjugate B)
  pair : ∀ B D, (patch B).Pair (patch D) (patch (B.sum D))
  compatiblePair : ∀ B D, (patch B).CompatiblePair (patch D) (patch (B.sum D)) (pair B D)

attribute [instance] LocalCylinderModels.top LocalCylinderModels.compact

namespace LocalCylinderModels

variable (W : LocalCylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)

def extend : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et where
  space := W.space
  model B := (W.patch B).extend
  reflect B := (W.reflect B).extend
  hermitian B := (W.patch B).hermitian_extend conjugation hermitianData eb et (W.reflect B) (W.hermitian B)
  conjugate B := (W.conjugate B).conjugate
  compatibleBar B := (W.patch B).compatibleBar_extend conjugation hermitianData eb _
    (W.conjugate B) (W.compatibleBar B)
  pair B D := (W.pair B D).extend
  compatiblePair B D := (W.pair B D).compatible (W.compatiblePair B D)

include W in
theorem rho_fixed (i : Component) (x : (sliceFunctor.obj i).germRep.carrier) :
    conjugation.subsetHomeo (sliceFunctor.obj i).germRep
      (point (Y := conjugation.barGermRep.obj (sliceFunctor.obj i).germRep)
        (rhoGerm conjugation hermitianData eb et i) x) = x :=
  W.extend.rho_fixed i x

end LocalCylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

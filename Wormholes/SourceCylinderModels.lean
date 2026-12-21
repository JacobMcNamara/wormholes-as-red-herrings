module

public import Wormholes.SourceGermRho
public import Wormholes.SourceCylinderModelBar
public import Wormholes.SourceCylinderModelPair
public import Wormholes.SourceCylinderModelCut
public import Wormholes.SpatialBoundaryInduction

/-!
# Compatible cylinders on products with time translations

For each boundary choose a model ℝ × B. The hypotheses in
`CylinderModels` express compatibility with the Hermitian
structure, conjugation and disjoint union. This is a sufficient
set of data for the construction in this group of lemmas.
Theorem 1.1 starts from the local action in §3.2.1.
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

structure CylinderModels (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
    (sliceFunctor : Component ⥤ Slice sources boundaryModel) (eb : hermitianData.bar ⋙ sliceFunctor =
      sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
      boundaryModel) where
  space : Boundary.{w} Component → Type b
  [top : ∀ B, TopologicalSpace (space B)]
  [compact : ∀ B, CompactSpace (space B)]
  model : ∀ B, CylinderModel sliceFunctor B (space B)
  reflect : ∀ B, (model B).translations.Reflect conjugation
  hermitian : ∀ B, (model B).Hermitian conjugation hermitianData eb et (reflect B)
  conjugate : ∀ B, (model ((Boundary.map hermitianData.bar).obj B)).translations.Conjugate
    (model B).translations conjugation
  compatibleBar : ∀ B, (model B).CompatibleBar conjugation hermitianData eb (model ((Boundary.map
    hermitianData.bar).obj B))
    (conjugate B)
  pair : ∀ B D, (model B).translations.Pair (model D).translations (model (B.sum D)).translations
  compatiblePair : ∀ B D, (model B).CompatiblePair (model D) (model (B.sum D)) (pair B D)

attribute [instance] CylinderModels.top CylinderModels.compact

namespace CylinderModels
variable (cylinderModels : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)

include cylinderModels in
theorem rho_fixed (i : Component) (x : (sliceFunctor.obj i).germRep.carrier) :
    conjugation.subsetHomeo (sliceFunctor.obj i).germRep
      (point (Y := conjugation.barGermRep.obj (sliceFunctor.obj i).germRep)
        (rhoGerm conjugation hermitianData eb et i) x) = x :=
  (cylinderModels.model (Boundary.singleton i)).rho_fixed conjugation hermitianData eb et
    (cylinderModels.reflect _) (cylinderModels.hermitian _)
    PUnit.unit x

end CylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep

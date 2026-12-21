module

public import Wormholes.SourceGluingDisjointUnion
public import Wormholes.SourceGermIdentify
public import Wormholes.SpatialBordismUnionSymm
public import Wormholes.SpatialBordismUnionAssoc
public import Wormholes.SpatialBordismUnionUnit
public import Wormholes.GluingByPairsAction

/-!
# Gluing 𝓧-manifolds along pairs of boundary components

Take 𝓧-isomorphism classes of compact regions with their
boundary identifications. First glue two copies of one spatial
manifold, possibly in the same connected component. The identities
proved for this operation give the action of every gluing diagram.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}


variable [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

/-- Gluing on regions with boundary B ⊔ (D ⊔ D^∨), including self-gluing. -/
def pairGluing :
    GluingByPairs hermitianData (Bordism.union.{u,v,h,v',u',z,k,w} sliceFunctor) where
  symm := (unions sliceFunctor).symmetric
  assoc := (unions sliceFunctor).associative
  empty := (prepare hermitianData (Boundary.empty Component)).symm ((identify o).symm 1)
  unit := (unions sliceFunctor).unitLeft (identify_initial o)
  gluePair := Bordism.gluePair o
  zero := gluePair_zero o
  natural := gluePair_natural o
  reverse := gluePair_reverse o
  iterate := gluePair_iterate o
  disjoint := gluePair_disjoint o

/-- Gluing and disjoint union at all boundaries. -/
def gluingAction :
    GluingAction hermitianData (Bordism.union.{u,v,h,v',u',z,k,w} sliceFunctor) :=
  (pairGluing o).toAction

end Wormholes.Source.SmoothStack.GermRep.Bordism

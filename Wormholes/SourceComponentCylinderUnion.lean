module

public import Wormholes.SourceComponentSelfBordisms
public import Wormholes.SourcePiecesIso
public import Wormholes.SourceGermCatalogueUnion
public import Wormholes.SpatialUnionEquivalence

/-!
# Cylinders and disjoint union of spatial manifolds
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


local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

namespace ComponentSelfBordisms

variable (a : ComponentSelfBordisms sliceFunctor B) (b : ComponentSelfBordisms sliceFunctor D)
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

theorem rep_with (q : a.Sum) : RepresentsBordism forgetArrow (a.arrow o) (a.incomingMap q)
    (a.outgoingMap q) := by
  have h := (a.rep o).transport (a.parts.compare q)
  have he : post (componentGerm) (a.incomingMap a.parts) (a.parts.compare q).hom = a.incomingMap q := by
    funext i
    exact (Category.assoc _ _ _).trans
      (congrArg ((a.part i).incomingMap ≫ ·) (a.parts.leg_compare q i))
  have hx : post (componentGerm) (a.outgoingMap a.parts) (a.parts.compare q).hom = a.outgoingMap q := by
    funext i
    exact (Category.assoc _ _ _).trans
      (congrArg ((a.part i).outgoingMap ≫ ·) (a.parts.leg_compare q i))
  erw [he,hx] at h
  exact h

def pair : ComponentSelfBordisms sliceFunctor (B.sum D) where
  part
    | .inl i => a.part i
    | .inr i => b.part i

theorem arrow_pair :
    (a.pair b).arrow o = (Bordism.union sliceFunctor).tensor hermitianData (a.arrow o) (b.arrow o) := by
  let q := Pieces.pair (a.pair b).region a.parts b.parts
  let t := germSumCone a.parts.compact b.parts.compact
  obtain ⟨p,hp⟩ := (unions sliceFunctor).tensor (a.rep o) (b.rep o)
  symm
  apply hp.iso ((a.pair b).rep_with o q) (p.compare t)
  · erw [post_join,← post_comp _ p.leftMap,← post_comp _ p.rightMap,
      UnionCone.compare_left,UnionCone.compare_right]
    funext i
    rcases i with i|i
    · exact Category.assoc (a.part i).incomingMap (a.parts.leg i) t.leftMap
    · exact Category.assoc (b.part i).incomingMap (b.parts.leg i) t.rightMap
  · erw [post_join,← post_comp _ p.leftMap,← post_comp _ p.rightMap,
      UnionCone.compare_left,UnionCone.compare_right]
    funext i
    rcases i with i|i
    · exact Category.assoc (a.part i).outgoingMap (a.parts.leg i) t.leftMap
    · exact Category.assoc (b.part i).outgoingMap (b.parts.leg i) t.rightMap

end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism

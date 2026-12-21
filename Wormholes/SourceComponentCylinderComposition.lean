module

public import Wormholes.SourceComponentSelfBordisms
public import Wormholes.SourcePiecesMap

/-!
# Gluing adjacent intervals on each connected component

The paired ends agree as germs of spacetime and all coincidences on points
occur within the same component. These two properties are passed
separately to the criterion for gluing.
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

local notation "germOf" => Functor.obj (germs sources)


namespace ComponentSelfBordisms

variable (a b m : ComponentSelfBordisms sliceFunctor B)

theorem gluedAlongBoundary (l : ∀ i, germOf (a.region i) ⟶ germOf (m.region i))
    (r : ∀ i, germOf (b.region i) ⟶ germOf (m.region i))
    (h : ∀ i, GluedRegions (a.part i).outgoingMap (b.part i).incomingMap (l i) (r i)) :
    GluedAlongBoundary (a.outgoingMap a.parts) (b.incomingMap b.parts)
      (a.parts.map m.parts l) (b.parts.map m.parts r) := by
  refine ⟨?_,a.parts.map_inj m.parts l (fun i => (h i).left),
    b.parts.map_inj m.parts r (fun i => (h i).right),?_,?_⟩
  · funext i
    change ((a.part i).outgoingMap ≫ a.parts.leg i) ≫ _ =
      ((b.part i).incomingMap ≫ b.parts.leg i) ≫ _
    rw [Category.assoc,a.parts.leg_map,Category.assoc (b.part i).incomingMap,b.parts.leg_map,
      ← Category.assoc,← Category.assoc,(h i).gluingSquare.commutes]
  · intro z
    obtain ⟨i,x,rfl⟩ := m.parts.cover z
    rcases (h i).cover x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨_,a.parts.point_map m.parts l i y⟩
    · exact Or.inr ⟨_,b.parts.point_map m.parts r i y⟩
  · intro x y e
    obtain ⟨i,u,rfl⟩ := a.parts.cover x
    obtain ⟨j,v,rfl⟩ := b.parts.cover y
    rw [Pieces.point_map,Pieces.point_map] at e
    obtain rfl := m.parts.index _ _ e
    obtain ⟨z,hz,hw⟩ := (h i).meet u v (m.parts.inj i e)
    exact ⟨i,z,(point_comp (a.part i).outgoingMap (a.parts.leg i) z).trans
      (congrArg (point (a.parts.leg i)) hz),
      (point_comp (b.part i).incomingMap (b.parts.leg i) z).trans
      (congrArg (point (b.parts.leg i)) hw)⟩

theorem append [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (h : ∀ i, (a.part i).Appends (b.part i) (m.part i)) :
    (gluingAction o).compose (b.arrow o) (a.arrow o) = m.arrow o := by
  choose l r h₁ h₂ h₃ using h
  apply compose_eq o (a.rep o) (b.rep o) (a.gluedAlongBoundary b m l r h₁)
  have he : along (a.incomingMap a.parts) (a.parts.map m.parts l) = m.incomingMap m.parts := by
    funext i
    change ((a.part i).incomingMap ≫ a.parts.leg i) ≫ _ = (m.part i).incomingMap ≫ m.parts.leg i
    rw [Category.assoc,a.parts.leg_map,← Category.assoc,h₂]
  have hx : along (b.outgoingMap b.parts) (b.parts.map m.parts r) = m.outgoingMap m.parts := by
    funext i
    change ((b.part i).outgoingMap ≫ b.parts.leg i) ≫ _ = (m.part i).outgoingMap ≫ m.parts.leg i
    rw [Category.assoc,b.parts.leg_map,← Category.assoc,h₃]
  rw [he,hx]
  exact m.rep o

end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism

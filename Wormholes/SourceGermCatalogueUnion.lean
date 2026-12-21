module

public import Wormholes.SourceGermCatalogue
public import Wormholes.SourceGermUnionBoundary
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialUnionEquivalence

/-!
# Disjoint union of regions with outgoing boundary identifications
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial Outward Outward.ComponentMaps

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} (sliceFunctor :
    Component ⥤ Slice sources boundaryModel)

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

def unionJoin (X Y : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).Item) :
    (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).Item :=
  let p := germSumCone X.index.boundaryIdentifications.compact Y.index.boundaryIdentifications.compact
  ⟨⟨GermRep.sum X.index.region Y.index.region, X.index.boundary.sum Y.index.boundary,
    ComponentMaps.join (componentGerm) (post (componentGerm) X.index.boundaryMaps p.leftMap)
      (post (componentGerm) Y.index.boundaryMaps p.rightMap),
    X.index.boundaryIdentifications.sum Y.index.boundaryIdentifications⟩⟩

def unionIso {X X' Y Y' : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).Item}
    (f : X ⟶ X') (g : Y ⟶ Y') : unionJoin sliceFunctor X Y ⟶ unionJoin sliceFunctor X' Y' := by
  let p := germSumCone X.index.boundaryIdentifications.compact Y.index.boundaryIdentifications.compact
  let q := germSumCone X'.index.boundaryIdentifications.compact Y'.index.boundaryIdentifications.compact
  let i := p.compare (q.rebase f.iso.symm g.iso.symm)
  have hl : p.leftMap ≫ i.hom = f.iso.hom ≫ q.leftMap := p.compare_left _
  have hr : p.rightMap ≫ i.hom = g.iso.hom ≫ q.rightMap := p.compare_right _
  refine ⟨i,Boundary.paired f.boundaryIso g.boundaryIso,?_⟩
  change post (componentGerm) (ComponentMaps.join (componentGerm) (post (componentGerm) X.index.boundaryMaps
    p.leftMap) (post (componentGerm) Y.index.boundaryMaps p.rightMap)) i.hom =
    ComponentMaps.pull (componentGerm) (Boundary.paired f.boundaryIso g.boundaryIso)
      (ComponentMaps.join (componentGerm) (post (componentGerm) X'.index.boundaryMaps q.leftMap)
        (post (componentGerm) Y'.index.boundaryMaps q.rightMap))
  erw [post_join,pull_pair,← post_comp,← post_comp,hl,hr]
  erw [post_comp ((outgoingRegions sliceFunctor).boundaryMaps X.index) f.iso.hom q.leftMap,
    post_comp ((outgoingRegions sliceFunctor).boundaryMaps Y.index) g.iso.hom q.rightMap]
  erw [f.compatible,g.compatible,post_pull,post_pull]
  rfl

def union : Outward.Union (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction where
  join := unionJoin sliceFunctor
  onIso := unionIso sliceFunctor
  compare _ _ := 𝟙 _
  natural f g := by erw [Category.comp_id, Category.id_comp]; rfl

theorem unions : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Unions (union sliceFunctor) := by
  intro X Y
  let p := germSumCone X.index.boundaryIdentifications.compact Y.index.boundaryIdentifications.compact
  refine ⟨p, Iso.refl p.apex, ?_⟩
  change post (componentGerm) (ComponentMaps.pull (componentGerm) (𝟙 _) _) (𝟙 _) = _
  erw [pull_id,post_id]
  rfl

end Wormholes.Source.SmoothStack.GermRep.Bordism

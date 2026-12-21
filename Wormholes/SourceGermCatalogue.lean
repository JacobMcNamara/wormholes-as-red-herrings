module

public import Wormholes.SourceGermRelabel

/-!
# Compact 𝓧-manifolds with the entire boundary outgoing

First represent a bordism ∅ ⟶ B by a compact region and outgoing
boundary identifications. We include all such representatives.
Using (3.10) for a bordism A ⟶ B replaces B by B ⊔ A^∨.
An 𝓧-isomorphism of representatives must respect the given
identifications. See `SourceGermRepresentative` for the resulting
equality criterion.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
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

/-- A compact region with boundary B, with the entire boundary
outgoing. B may have any finite number of components. -/
structure OutgoingRegion (sliceFunctor : Component ⥤ Slice sources boundaryModel) where
  region : sources.GermRep
  boundary : Boundary.{w} Component
  boundaryMaps : BoundaryMaps sliceFunctor boundary region
  boundaryIdentifications : OutgoingBoundary boundaryMaps

def outgoingRegions (sliceFunctor : Component ⥤ Slice sources boundaryModel) :
    OutgoingRegions.{w} (sliceFunctor ⋙ Slice.forget sources boundaryModel)
      (OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor) where
  region U := germOf U.region
  boundary := OutgoingRegion.boundary
  boundaryMaps := OutgoingRegion.boundaryMaps

variable {a : BoundaryMaps sliceFunctor B X}

theorem OutgoingBoundary.represents (h : OutgoingBoundary a) :
    ∃ f : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B,
      (outgoingRegions sliceFunctor).realization.RepresentsOutgoing f (M := germOf X) a := by
  let P := outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor
  let l : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor := ⟨X,B,a,h⟩
  refine ⟨present (R := P.restriction) (P.item l) (𝟙 B),?_⟩
  have he := P.realization.representsOutgoing_present (P.item l) (𝟙 B)
  change P.realization.RepresentsOutgoing _ (ComponentMaps.pull (componentGerm) (𝟙 B) a) at he
  erw [pull_id] at he
  exact he

theorem has_outgoing (f : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B) :
    ∃ (X : sources.GermRep) (a : BoundaryMaps sliceFunctor B X),
      (outgoingRegions sliceFunctor).realization.RepresentsOutgoing f (M := germOf X) a ∧
        OutgoingBoundary a := by
  obtain ⟨m,c,rfl⟩ := presentation f
  exact ⟨m.index.region,_,(outgoingRegions sliceFunctor).realization.representsOutgoing_present m c,
    m.index.boundaryIdentifications.relabel c⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep

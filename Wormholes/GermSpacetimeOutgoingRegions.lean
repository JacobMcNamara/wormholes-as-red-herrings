module

public import Wormholes.GermSpacetimeBoundaryIdentifications
public import Wormholes.SpatialOutgoingBoundaryIdentifications
public import Wormholes.SpatialBoundaryIdentifications

/-!
# Compact regions with the full boundary taken as outgoing

An object consists of a compact region with 𝓧-structure, a disjoint
union of spatial components and maps identifying it with the full
boundary. The future side of each component points out of the region.
An isomorphism must respect the 𝓧-structure and the boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B C : Boundary.{z} N} {U V W : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}


structure Outgoing (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).region.carrier)
    (a : ComponentMaps Φ A U) : Prop where
  regular : BoundaryModel smoothModel boundaryModel U.region.carrier
  embedded : Embedded a
  sides : ∀ i, Region.Pulls (a i).val (σ (A.piece i)).futureᶜ
  boundary : frontier U.region.carrier = componentImages a

structure OutgoingRegion (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).region.carrier) where
  region : StructuredRegion action
  boundary : Boundary.{z} N
  boundaryMaps : ComponentMaps Φ boundary region
  boundaryIdentifications : Outgoing boundaryModel σ boundaryMaps

def outgoingRegions (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).region.carrier) :
    OutgoingRegions.{z} Φ (OutgoingRegion.{u,v,h,w,z} boundaryModel σ) where
  region := OutgoingRegion.region
  boundary := OutgoingRegion.boundary
  boundaryMaps := OutgoingRegion.boundaryMaps

theorem Outgoing.represents (h : Outgoing boundaryModel σ a) :
    ∃ f : OutgoingIsoClass (outgoingRegions boundaryModel σ).restriction A,
      (outgoingRegions boundaryModel σ).realization.RepresentsOutgoing f a := by
  let P := outgoingRegions.{u,v,h,w,z} boundaryModel σ
  let l : OutgoingRegion.{u,v,h,w,z} boundaryModel σ := ⟨U,A,a,h⟩
  refine ⟨present (R := P.restriction) (P.item l) (𝟙 A),?_⟩
  have he := P.realization.representsOutgoing_present (P.item l) (𝟙 A)
  change P.realization.RepresentsOutgoing _ (pull Φ (𝟙 A) a) at he
  rwa [pull_id] at he

end Wormholes.Spatial.Germ.Spacetime

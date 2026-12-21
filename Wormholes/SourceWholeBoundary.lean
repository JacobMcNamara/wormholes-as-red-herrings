module

public import Wormholes.SourceBoundaryFilling
public import Wormholes.SourceGermFamilyEmbedded

/-!
# Fillings with a single identification of the whole boundary

A filling with prescribed boundary can be given by one identification with the full
frontier or by its restrictions to the connected components. This is
a bijection before dividing out isomorphisms of fillings.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Filter Wormholes.Spatial.Germ
open scoped Topology Manifold

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {boundaryModel : Set ModelSpace}

local notation "germOf" => Functor.obj (germs sources)

/-- A compact filling with its entire parametrized outer boundary. -/
structure WholeFilling (S : CoorientedGermRep sources) extends RegionWithBoundaryMap S.germRep where
  outward : OmitsSide boundaryMap S.sides.future

namespace Bordism

open Wormholes.Spatial

universe z k
variable {Component : Type z} [Groupoid.{k} Component] {sliceFunctor : Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
  (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))

theorem restrict_desc {X : sources.GermRep} (m : germOf boundaryUnion.apex.germRep ⟶ germOf X) :
    boundaryUnion.desc (fun i => boundaryUnion.leg i ≫ m) = m := by
  exact boundaryUnion.ext fun i => boundaryUnion.leg_desc _ i

def Filling.whole (x : Filling sliceFunctor B) : WholeFilling boundaryUnion.apex where
  region := x.region
  compact := x.outward.compact
  boundaryMap := boundaryUnion.desc x.boundaryMaps
  injective := boundaryUnion.injective_desc x.boundaryMaps x.outward.embedded.inj x.outward.embedded.disjoint
  boundary := (boundaryUnion.image_desc x.boundaryMaps).trans x.outward.boundary.symm
  outward := boundaryUnion.future_desc x.boundaryMaps x.outward.sides

def fromWhole (x : WholeFilling boundaryUnion.apex) : Filling sliceFunctor B where
  region := x.region
  boundaryMaps i := boundaryUnion.leg i ≫ x.boundaryMap
  outward := {
    compact := x.compact
    embedded := {
      inj := fun i a b h => by
        rw [point_comp,point_comp] at h
        exact boundaryUnion.leg_injective i (x.injective h)
      disjoint := fun _ _ h => disjoint_post x.injective (boundaryUnion.leg_disjoint h) }
    sides := (boundaryUnion.future x.boundaryMap).mp x.outward
    boundary := by
      change frontier x.region.carrier = ⋃ i, spatialImage (boundaryUnion.leg i ≫ x.boundaryMap)
      rw [← boundaryUnion.image_desc,restrict_desc,x.boundary] }

theorem whole_fromWhole (x : WholeFilling boundaryUnion.apex) :
    (fromWhole boundaryUnion x).whole boundaryUnion = x := by
  rcases x with ⟨⟨r,h,m,a,b⟩,y⟩
  simp only [Filling.whole,fromWhole,restrict_desc]

theorem fromWhole_whole (x : Filling sliceFunctor B) : fromWhole boundaryUnion (x.whole boundaryUnion) = x := by
  rcases x with ⟨r,e,h⟩
  simp only [Filling.whole,fromWhole,boundaryUnion.leg_desc]

def wholeEquiv : Filling sliceFunctor B ≃ WholeFilling boundaryUnion.apex where
  toFun x := x.whole boundaryUnion
  invFun := fromWhole boundaryUnion
  left_inv := fromWhole_whole boundaryUnion
  right_inv := whole_fromWhole boundaryUnion

end Bordism
end Wormholes.Source.SmoothStack.GermRep

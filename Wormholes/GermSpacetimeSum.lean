module

public import Wormholes.GermSpacetimeSumMaps
public import Wormholes.GermXStructureDisjoint
public import Wormholes.GermRegionPoints
public import Wormholes.SpatialGluingIso

/-!
# Disjoint unions of regions with 𝓧-structure

Take the images of the compact regions in the disjoint union of
their ambient manifolds. Glue their germs of 𝓧-structures there
and use the two identifications with the images to deduce the
universal property.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter Set CategoryTheory
open scoped Topology Manifold ContDiff

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  (A B : StructuredRegion action)

def sumCone : Outward.UnionCone A B := by
  let Z := sum A.region.index B.region.index
  let s : Set Z.space := Sum.inl '' A.region.carrier
  let t : Set Z.space := Sum.inr '' B.region.carrier
  have hs : IsCompact s := A.region.compact.image continuous_inl
  have ht : IsCompact t := B.region.compact.image continuous_inr
  have hd : Disjoint s t := by
    apply disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    cases h
  let i := sumLeft A.region B.region.index
  let j := sumRight A.region.index B.region
  let x : SectionGerm (sheaves Z) s := action.pull i.inv A.xStructure
  let y : SectionGerm (sheaves Z) t := action.pull j.inv B.xStructure
  let a : StructuredRegion.piece action hs x ≅ A := StructuredRegion.iso i.symm rfl
  let b : StructuredRegion.piece action ht y ≅ B := StructuredRegion.iso j.symm rfl
  exact (StructuredRegion.disjointUnion action hs ht hd x y).rebase a b

theorem sumCone_index :
    (sumCone A B).apex.region.index = sum A.region.index B.region.index := rfl

theorem sumCone_carrier :
    (sumCone A B).apex.region.carrier =
      Sum.inl '' A.region.carrier ∪ Sum.inr '' B.region.carrier := rfl

def sumConeLeftRep : Region.Rep A.region (sumCone A B).apex.region :=
  Region.Rep.ofMap Sum.inl (fun _ hx => Or.inl (mem_image_of_mem _ hx))
    (exists_image_iso (A := A.region) (Y := sum A.region.index B.region.index) Sum.inl
      ContMDiff.inl isOpen_range_inl (fun x =>
        ⟨Sum.elim id (fun _ => x), fun _ => rfl, contMDiff_id.sumElim contMDiff_const⟩)).choose

def sumConeRightRep : Region.Rep B.region (sumCone A B).apex.region :=
  Region.Rep.ofMap Sum.inr (fun _ hx => Or.inr (mem_image_of_mem _ hx))
    (exists_image_iso (A := B.region) (Y := sum A.region.index B.region.index) Sum.inr
      ContMDiff.inr isOpen_range_inr (fun x =>
        ⟨Sum.elim (fun _ => x) id, fun _ => rfl, contMDiff_const.sumElim contMDiff_id⟩)).choose

theorem sumCone_left_val : (sumCone A B).leftMap.val = Region.mk (sumConeLeftRep A B) := rfl

theorem sumCone_right_val : (sumCone A B).rightMap.val = Region.mk (sumConeRightRep A B) := rfl

theorem sumCone_left (x : A.region.carrier) :
    (Region.point (sumCone A B).leftMap.val x).val = Sum.inl x.val :=
  Option.some.inj (Region.point_mk (sumConeLeftRep A B) x).symm

theorem sumCone_right (x : B.region.carrier) :
    (Region.point (sumCone A B).rightMap.val x).val = Sum.inr x.val :=
  Option.some.inj (Region.point_mk (sumConeRightRep A B) x).symm

end Wormholes.Spatial.Germ.Spacetime

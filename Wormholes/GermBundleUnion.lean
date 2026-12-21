module

public import Wormholes.GermBundleSum
public import Wormholes.GermBundleOutgoingRegions
public import Wormholes.GermSpacetimeUnion

/-!
# Disjoint union of bordisms with discrete principal bundles

Use the disjoint union of regions with 𝓧-structure and of their
bundles. The boundary identifications include the bundle maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Set CategoryTheory Outward Outward.ComponentMaps
open Spacetime (spaces rule)

universe u v h w z t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle action G}
  {A B : Boundary.{z} N} {U V : RegionWithBundle action G}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B V}

theorem outgoing_union (ha : Spacetime.Outgoing boundaryModel σ (downValues Φ a))
    (hb : Spacetime.Outgoing boundaryModel σ (downValues Φ b)) :
    Spacetime.Outgoing boundaryModel σ (downValues Φ
      (ComponentMaps.join Φ (post Φ a (sum U V).leftMap) (post Φ b (sum U V).rightMap))) := by
  rw [down_join]
  exact ha.union hb

variable (boundaryModel σ)

def unionJoin (X Y : (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).Item) :
    (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).Item :=
  ⟨⟨(sum X.index.region Y.index.region).apex, X.index.boundary.sum Y.index.boundary,
    ComponentMaps.join Φ (post Φ X.index.boundaryMaps (sum X.index.region Y.index.region).leftMap)
      (post Φ Y.index.boundaryMaps (sum X.index.region Y.index.region).rightMap),
    outgoing_union X.index.boundaryIdentifications Y.index.boundaryIdentifications⟩⟩

def unionIso {X X' Y Y' : (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).Item} (f : X ⟶ X') (g : Y ⟶ Y') :
    unionJoin boundaryModel σ X Y ⟶ unionJoin boundaryModel σ X' Y' := by
  let p := sum X.index.region Y.index.region
  let q := sum X'.index.region Y'.index.region
  let i := p.compare (q.rebase f.iso.symm g.iso.symm)
  have hl : p.leftMap ≫ i.hom = f.iso.hom ≫ q.leftMap := p.compare_left _
  have hr : p.rightMap ≫ i.hom = g.iso.hom ≫ q.rightMap := p.compare_right _
  refine ⟨i, Boundary.paired f.boundaryIso g.boundaryIso, ?_⟩
  change post Φ (ComponentMaps.join Φ (post Φ X.index.boundaryMaps p.leftMap)
    (post Φ Y.index.boundaryMaps p.rightMap)) i.hom =
    pull Φ (Boundary.paired f.boundaryIso g.boundaryIso)
      (ComponentMaps.join Φ (post Φ X'.index.boundaryMaps q.leftMap) (post Φ Y'.index.boundaryMaps q.rightMap))
  rw [post_join, pull_pair, ← post_comp, ← post_comp, hl, hr]
  erw [post_comp X.index.boundaryMaps f.iso.hom q.leftMap, post_comp Y.index.boundaryMaps g.iso.hom q.rightMap]
  erw [f.compatible, g.compatible, post_pull, post_pull]
  rfl

def union : Outward.Union (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).restriction where
  join := unionJoin boundaryModel σ
  onIso := unionIso boundaryModel σ
  compare _ _ := 𝟙 _
  natural f g := by erw [Category.comp_id, Category.id_comp]; rfl

theorem unions : (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).realization.Unions (union boundaryModel σ) := by
  intro X Y
  let p := sum X.index.region Y.index.region
  refine ⟨p, Iso.refl p.apex, ?_⟩
  change post Φ (pull Φ (𝟙 _) _) (𝟙 _) = _
  erw [pull_id, post_id]
  rfl

end Wormholes.Spatial.Germ.RegionWithBundle

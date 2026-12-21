module

public import Wormholes.GermSpacetimeOutgoingRegions
public import Wormholes.GermSpacetimeFamily
public import Wormholes.GermSpacetimeSplit
public import Wormholes.GermSpacetimeGluingEmpty
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialUnionEquivalence

/-!
# Disjoint union of compact regions with 𝓧-structure

Gluing along ∅ preserves the germs of spacetime at all boundary
components. The two outgoing boundary identifications therefore
give one on the disjoint union. Use the coproduct to compare
choices of representatives.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory StructuredRegion Outward Outward.ComponentMaps

universe u v h w z
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B : Boundary.{z} N} {U V : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {c : ComponentMaps Φ B V}

private theorem empty_image (f : emptyStructuredRegion action ⟶ U) : Region.image f.val = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨x, rfl⟩
  exact notMem_empty _ x.property

theorem Outgoing.union (ha : Outgoing boundaryModel σ a) (hc : Outgoing boundaryModel σ c) :
    Outgoing boundaryModel σ (ComponentMaps.join Φ (post Φ a (sumCone U V).leftMap)
      (post Φ c (sumCone U V).rightMap)) := by
  let f := StructuredRegion.fromEmpty (emptyStructuredRegion action) rfl U
  let g := StructuredRegion.fromEmpty (emptyStructuredRegion action) rfl V
  have h := empty_result f g rfl
  refine ⟨h.regular ha.regular hc.regular, ?_, ?_, ?_⟩
  · refine (embedded_join _ _).mpr ⟨ha.embedded.post h.inj_left,
      hc.embedded.post h.inj_right, ?_⟩
    rw [componentImages_post, componentImages_post]
    apply disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
    have hx := (h.overlap x y (Subtype.ext he.symm)).1
    rw [empty_image] at hx
    exact notMem_empty _ hx
  · rintro (i | j)
    · exact (ha.sides i).exterior h.exterior_left (by rw [empty_image]; exact disjoint_empty _)
    · exact (hc.sides j).exterior h.exterior_right (by rw [empty_image]; exact disjoint_empty _)
  · rw [h.boundary, empty_image, empty_image, sdiff_empty, sdiff_empty, ha.boundary, hc.boundary,
      componentImages_join, componentImages_post, componentImages_post]

variable (boundaryModel σ)

def unionJoin (X Y : (outgoingRegions.{u,v,h,w,z} boundaryModel σ).Item) :
    (outgoingRegions.{u,v,h,w,z} boundaryModel σ).Item :=
  ⟨⟨(sumCone X.index.region Y.index.region).apex, X.index.boundary.sum Y.index.boundary,
    ComponentMaps.join Φ (post Φ X.index.boundaryMaps (sumCone X.index.region Y.index.region).leftMap)
      (post Φ Y.index.boundaryMaps (sumCone X.index.region Y.index.region).rightMap),
    X.index.boundaryIdentifications.union Y.index.boundaryIdentifications⟩⟩

def unionIso {X X' Y Y' : (outgoingRegions.{u,v,h,w,z} boundaryModel σ).Item} (f : X ⟶ X') (g : Y ⟶ Y') :
    unionJoin boundaryModel σ X Y ⟶ unionJoin boundaryModel σ X' Y' := by
  let p := sumCone X.index.region Y.index.region
  let q := sumCone X'.index.region Y'.index.region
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

def union : Outward.Union (outgoingRegions.{u,v,h,w,z} boundaryModel σ).restriction where
  join := unionJoin boundaryModel σ
  onIso := unionIso boundaryModel σ
  compare _ _ := 𝟙 _
  natural f g := by erw [Category.comp_id, Category.id_comp]; rfl

theorem unions : (outgoingRegions.{u,v,h,w,z} boundaryModel σ).realization.Unions (union boundaryModel σ) := by
  intro X Y
  let p := sumCone X.index.region Y.index.region
  refine ⟨p, Iso.refl p.apex, ?_⟩
  change post Φ (pull Φ (𝟙 _) _) (𝟙 _) = _
  erw [pull_id, post_id]
  rfl

end Wormholes.Spatial.Germ.Spacetime

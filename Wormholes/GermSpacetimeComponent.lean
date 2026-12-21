module

public import Wormholes.GermSpacetimeFamily
public import Wormholes.GermRegionFacingCover
public import Wormholes.GermRegionImage

/-!
# The common boundary as a union of components

For each component one map is incoming and the other outgoing.
The component images cover the boundary to be glued. Injectivity
of the maps on each component and disjointness of their images
give injectivity on their union.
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
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {A B D : StructuredRegion action} {ι : Type*} {C : ι → StructuredRegion action}
  (q : FamilySum C)
  {a : ∀ i, C i ⟶ A} {b : ∀ i, C i ⟶ B}
open StructuredRegion


def Embedded (a : ∀ i, C i ⟶ A) : Prop :=
  (∀ i, Function.Injective (Region.point (a i).val)) ∧
    Pairwise (fun i j => Disjoint (Region.image (a i).val) (Region.image (a j).val))

namespace FamilySum

def desc (a : ∀ i, C i ⟶ A) : q.apex ⟶ A := (q.universal a).choose

theorem leg_desc (a : ∀ i, C i ⟶ A) (i : ι) : q.leg i ≫ q.desc a = a i :=
  (q.universal a).choose_spec.1 i

theorem point_desc (a : ∀ i, C i ⟶ A) (i : ι) (x : (C i).region.carrier) :
    Region.point (q.desc a).val (Region.point (q.leg i).val x) = Region.point (a i).val x := by
  rw [← Region.point_comp,← comp_val,q.leg_desc]

theorem image_desc (a : ∀ i, C i ⟶ A) :
    Region.image (q.desc a).val = ⋃ i, Region.image (a i).val := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,y,rfl⟩ := q.cover x
    exact mem_iUnion.mpr ⟨i,y,congrArg Subtype.val (q.point_desc a i y).symm⟩
  · intro z hz
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hz
    exact ⟨Region.point (q.leg i).val y,congrArg Subtype.val (q.point_desc a i y)⟩

theorem desc_injective (h : Embedded a) : Function.Injective (Region.point (q.desc a).val) := by
  intro x y he
  obtain ⟨i,z,rfl⟩ := q.cover x
  obtain ⟨j,w,rfl⟩ := q.cover y
  rw [q.point_desc,q.point_desc] at he
  by_cases hij : i = j
  · subst j
    rw [h.1 i he]
  · exact False.elim (disjoint_left.mp (h.2 hij) ⟨z,rfl⟩
      ⟨w,congrArg Subtype.val he.symm⟩)

theorem facing (h : ∀ i, Region.Facing (a i).val (b i).val) :
    Region.Facing (q.desc a).val (q.desc b).val := by
  refine Region.facing_of_cover (Rule.etale_open smoothModel (spaces smoothModel))
    (U := fun i => (C i).region) (fun i => (q.leg i).val) q.cover ?_
  intro i
  rw [← comp_val,← comp_val,leg_desc,leg_desc]
  exact h i

end FamilySum

end Wormholes.Spatial.Germ.Spacetime

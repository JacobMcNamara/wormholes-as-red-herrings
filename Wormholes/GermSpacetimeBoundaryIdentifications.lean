module

public import Wormholes.GermSpacetimeComponent
public import Wormholes.GermSpacetimeResult
public import Wormholes.SpatialComponentMaps

/-!
# Identifying the boundary of a bordism N ∶ A → B (§3.1)

We represent N by a compact region of a spacetime with 𝓧-structure.
The maps from the germs of spacetime of A and B embed their components
and identify A ⊔ B with the full boundary of N. Near A, N lies on
the future side. Near B, N lies on the past side.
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


/-- The union of the images of the given family of boundary components. -/
def componentImages (a : ComponentMaps Φ A U) : Set U.region.index.space :=
  ⋃ i, Region.image (a i).val

theorem image_componentImages (a : ComponentMaps Φ A U) (i : A.Index) :
    Region.image (a i).val ⊆ componentImages a := subset_iUnion (fun j => Region.image (a j).val) i

theorem componentImages_post (a : ComponentMaps Φ A U) (l : U ⟶ W) :
    componentImages (post Φ a l) = Region.direct l.val (componentImages a) := by
  unfold componentImages
  rw [Region.direct_iUnion]
  exact iUnion_congr fun i => Region.image_comp_direct (a i).val l.val

theorem Embedded.post {l : U ⟶ W} (h : Embedded a)
    (hl : Function.Injective (Region.point l.val)) : Embedded (post Φ a l) := by
  constructor
  · intro i x y he
    change Region.point ((a i).val ≫ l.val) x = Region.point ((a i).val ≫ l.val) y at he
    rw [Region.point_comp,Region.point_comp] at he
    exact h.1 i (hl he)
  · intro i j hij
    change Disjoint (Region.image ((a i).val ≫ l.val)) (Region.image ((a j).val ≫ l.val))
    rw [Region.image_comp_direct,Region.image_comp_direct]
    exact Region.direct_disjoint hl (h.2 hij)

/-- The conditions on the incoming and outgoing boundary identifications
a and b, including the side determined by each arrow of time. -/
structure IdentifiesBoundary (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).region.carrier)
    (a : ComponentMaps Φ A U) (b : ComponentMaps Φ B U) : Prop where
  regular : BoundaryModel smoothModel boundaryModel U.region.carrier
  incomingEmbedded : Embedded a
  outgoingEmbedded : Embedded b
  incoming : ∀ i, Region.Pulls (a i).val (σ (A.piece i)).pastᶜ
  outgoing : ∀ i, Region.Pulls (b i).val (σ (B.piece i)).futureᶜ
  separate : Disjoint (componentImages a) (componentImages b)
  boundary : frontier U.region.carrier = componentImages a ∪ componentImages b

namespace IdentifiesBoundary

theorem incoming_eq (h : IdentifiesBoundary boundaryModel σ a b) :
    frontier U.region.carrier \ componentImages b = componentImages a := by
  rw [h.boundary]
  exact union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp h.separate).subset

theorem outgoing_eq (h : IdentifiesBoundary boundaryModel σ a b) :
    frontier U.region.carrier \ componentImages a = componentImages b := by
  rw [h.boundary,union_comm]
  exact union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp h.separate.symm).subset

theorem facing (h : IdentifiesBoundary boundaryModel σ a b) (k : IdentifiesBoundary boundaryModel σ c d)
    (i : B.Index) :
    Region.Facing (b i).val (c i).val :=
  Region.facing_of_sides (σ (B.piece i)) (h.outgoing i) (k.incoming i)

end IdentifiesBoundary

end Wormholes.Spatial.Germ.Spacetime

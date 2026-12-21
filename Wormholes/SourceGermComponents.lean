module

public import Wormholes.SourceBoundaryMaps
public import Mathlib.Topology.Connected.Clopen

/-!
# The connected components of the boundary

The compact connected spatial manifolds map onto pairwise disjoint
closed subsets covering the boundary. Each image is therefore a
whole connected component.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component} {a : BoundaryMaps sliceFunctor B X}

abbrev edgeImage (a : BoundaryMaps sliceFunctor B X) (i : B.Index) : Set X.ambient.base.space :=
  spatialImage (X := X) (S := (boundaryComponents sliceFunctor B i).germRep) (a i)

theorem edge_compact (a : BoundaryMaps sliceFunctor B X) (i : B.Index) : IsCompact (edgeImage a i) :=
  spatialImage_compact (boundaryComponents sliceFunctor B i).compact (a i)

theorem edge_connected (a : BoundaryMaps sliceFunctor B X) (i : B.Index) : IsConnected (edgeImage a i) := by
  let _ : ConnectedSpace (boundaryComponents sliceFunctor B i).germRep.carrier :=
    isConnected_iff_connectedSpace.mp (sliceFunctor.obj (B.piece i)).connected
  exact isConnected_range (continuous_subtype_val.comp (point_continuous (a i)))

namespace OutgoingBoundary

theorem edge_subset (h : OutgoingBoundary a) (i : B.Index) :
    edgeImage a i ⊆ frontier X.carrier := by
  rw [h.boundary]
  exact boundaryImage_mem a i

theorem component (h : OutgoingBoundary a) (i : B.Index) {x : X.ambient.base.space}
    (hx : x ∈ edgeImage a i) :
    connectedComponentIn (frontier X.carrier) x = edgeImage a i := by
  refine Subset.antisymm ?_
    ((edge_connected a i).isPreconnected.subset_connectedComponentIn hx (h.edge_subset i))
  let T := ⋃ j : {j : B.Index // j ≠ i}, edgeImage a j.val
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j => (edge_compact a j.val).isClosed
  have hdis : Disjoint (edgeImage a i) T := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact disjoint_left.mp (h.embedded.disjoint j.property.symm) hz hj
  have hcov : frontier X.carrier ⊆ edgeImage a i ∪ T := by
    rw [h.boundary]
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases he : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hc := (connectedComponentIn_subset (frontier X.carrier) x).trans hcov
  intro y hy
  by_contra hn
  obtain ⟨z, _, hi, ht⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (edge_compact a i).isClosed hT hc
    ⟨x, mem_connectedComponentIn (h.edge_subset i hx), hx⟩ ⟨y, hy, (hc hy).resolve_left hn⟩
  exact disjoint_left.mp hdis hi ht

def sample (h : OutgoingBoundary a) (i : B.Index) : frontier X.carrier :=
  ⟨(edge_connected a i).nonempty.choose,
    h.edge_subset i (edge_connected a i).nonempty.choose_spec⟩

theorem sample_mem (h : OutgoingBoundary a) (i : B.Index) :
    (h.sample i).val ∈ edgeImage a i :=
  (edge_connected a i).nonempty.choose_spec

theorem sample_iff (h : OutgoingBoundary a) (i : B.Index) (x : frontier X.carrier) :
    ConnectedComponents.mk x = ConnectedComponents.mk (h.sample i) ↔ x.val ∈ edgeImage a i := by
  rw [ConnectedComponents.coe_eq_coe', ← h.component i (h.sample_mem i),
    connectedComponentIn_eq_image (h.sample i).property]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => (Subtype.ext e : y = x) ▸ hy⟩

/-- The indices parametrize precisely the connected components, including for the empty frontier. -/
def componentEquiv (h : OutgoingBoundary a) : B.Index ≃ ConnectedComponents (frontier X.carrier) :=
  Equiv.ofBijective (fun i => ConnectedComponents.mk (h.sample i)) (by
    constructor
    · intro i j he
      by_contra ne
      exact disjoint_left.mp (h.embedded.disjoint ne) (h.sample_mem i) ((h.sample_iff j _).mp he)
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have hx : x.val ∈ boundaryImage a := (Set.ext_iff.mp h.boundary x.val).mp x.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, ((h.sample_iff i x).mpr hi).symm⟩)

theorem componentEquiv_iff (h : OutgoingBoundary a) (i : B.Index) (x : frontier X.carrier) :
    ConnectedComponents.mk x = h.componentEquiv i ↔ x.val ∈ edgeImage a i :=
  h.sample_iff i x

end OutgoingBoundary

end Wormholes.Source.SmoothStack.GermRep.Bordism

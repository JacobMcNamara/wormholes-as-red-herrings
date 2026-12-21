module

public import Wormholes.SourceSpatialShape
public import Wormholes.SourceGermComponents
public import Wormholes.SourceGermFamily

/-!
# Splitting arbitrary cooriented spatial slices

The components are taken inside the given ambient 𝓧-manifold. Each side
and each smooth chart restricts without making a choice of collar or
of a global extension of the 𝓧-structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Filter Wormholes.Spatial.Germ
open scoped Topology Manifold

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {d : ℕ} {sources : SmoothStack.{u,0,0,v',u'} (𝓡 d) descentLevel}


/-- The smooth boundary chart condition, without connectedness. -/
structure Hypersurface (sources : SmoothStack.{u,0,0,v',u'} (𝓡 d) descentLevel) extends CoorientedGermRep
    sources where
  futureModel : ∀ x ∈ germRep.carrier, BoundaryModelAt (𝓡 d) (halfSpace d) sides.futureᶜ x
  pastModel : ∀ x ∈ germRep.carrier, BoundaryModelAt (𝓡 d) (halfSpace d) sides.pastᶜ x

namespace Hypersurface

variable (S : Hypersurface sources)

abbrev Components := ConnectedComponents S.germRep.carrier

theorem locallyConnected : LocallyConnectedSpace S.germRep.carrier :=
  locallyConnected_side S.sides (convex_frontier_halfSpace d) S.futureModel

instance finite : Finite S.Components := by
  let _ := S.locallyConnected
  let _ := isCompact_iff_compactSpace.mp S.compact
  exact inferInstanceAs (Finite (ConnectedComponents S.germRep.carrier))

def piece (i : S.Components) : Set S.germRep.ambient.base.space :=
  Subtype.val '' ((ConnectedComponents.mk : S.germRep.carrier → S.Components) ⁻¹' {i})

theorem mem_piece (i : S.Components) (x : S.germRep.carrier) :
    x.val ∈ S.piece i ↔ ConnectedComponents.mk x = i := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,h,he⟩
  exact (congrArg ConnectedComponents.mk (Subtype.ext he : y = x)).symm.trans h

theorem contains (x : S.germRep.carrier) : x.val ∈ S.piece (ConnectedComponents.mk x) :=
  (S.mem_piece _ _).mpr rfl

theorem subset (i : S.Components) : S.piece i ⊆ S.germRep.carrier :=
  fun _ ⟨x,_,hx⟩ => hx ▸ x.property

theorem separate : Pairwise fun i j => Disjoint (S.piece i) (S.piece j) := by
  intro i j n
  apply disjoint_left.mpr
  intro x a b
  let y : S.germRep.carrier := ⟨x,S.subset i a⟩
  exact n (((S.mem_piece _ y).mp a).symm.trans ((S.mem_piece _ y).mp b))

theorem compact_piece (i : S.Components) : IsCompact (S.piece i) := by
  let _ := isCompact_iff_compactSpace.mp S.compact
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  unfold piece
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem connected_piece (i : S.Components) : IsConnected (S.piece i) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  unfold piece
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem local_piece (i : S.Components) (x : S.germRep.ambient.base.space) (hx : x ∈ S.piece i) :
    ∀ᶠ y in 𝓝 x, y ∈ S.piece i ↔ y ∈ S.germRep.carrier := by
  let R := ⋃ j : {j : S.Components // j ≠ i}, S.piece j.val
  have hc : IsClosed R := isClosed_iUnion_of_finite fun j => (S.compact_piece j.val).isClosed
  have h : x ∉ R := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (S.separate j.property) hj hx
  filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy
  refine ⟨fun k => S.subset i k,fun k => ?_⟩
  let z : S.germRep.carrier := ⟨y,k⟩
  apply (S.mem_piece i z).mpr
  exact Classical.byContradiction fun h' =>
    hy (mem_iUnion.mpr ⟨⟨ConnectedComponents.mk z,h'⟩,S.contains z⟩)

def slice (i : S.Components) : Slice sources (halfSpace d) where
  germRep := onSet S.germRep.ambient (S.piece i)
  compact := S.compact_piece i
  sides := {
    future := S.sides.future
    past := S.sides.past
    open_future := S.sides.open_future
    open_past := S.sides.open_past
    accum_future := (S.subset i).trans S.sides.accum_future
    accum_past := (S.subset i).trans S.sides.accum_past
    local_sides := fun x hx => by
      filter_upwards [S.local_piece i x hx,S.sides.local_sides x (S.subset i hx)] with y e h
      exact ⟨e.trans h.1,h.2⟩ }
  connected := S.connected_piece i
  futureModel x hx := S.futureModel x (S.subset i hx)
  pastModel x hx := S.pastModel x (S.subset i hx)

end Hypersurface
end Wormholes.Source.SmoothStack.GermRep

module

public import Wormholes.Projectors

/-!
# Maximal orthogonal families of minimal subprojections

Zorn's lemma applies because the union of a chain remains pairwise orthogonal.
The family may be empty. Showing that it exhausts the given projection
requires a separate existence argument for minimal projections in a remainder.
-/

@[expose] public section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- A minimal projection below `p` cannot be orthogonal to all members of
a maximal orthogonal family below `p`. -/
theorem exists_maximal_orthogonal {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (_hp : IsProjector partitionFunction traceFolds leftFamily) :
    ∃ s : Set (bordisms.LeftFamily partitionFunction A A),
      (∀ q ∈ s, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily) ∧ s.Pairwise Orthogonal ∧
      ∀ r, MinimalProjector partitionFunction traceFolds r → Under r leftFamily → (∀ q ∈ s, Orthogonal q r) →
        False := by
  let families : Set (Set (bordisms.LeftFamily partitionFunction A A)) :=
    {s | (∀ q ∈ s, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily) ∧ s.Pairwise Orthogonal}
  have bound : ∀ c ⊆ families, IsChain (· ⊆ ·) c → ∃ u ∈ families, ∀ s ∈ c, s ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro q hq
      obtain ⟨s, hs, hqs⟩ := Set.mem_sUnion.mp hq
      exact (hc hs).1 q hqs
    · exact (Set.pairwise_sUnion hchain.directedOn).mpr fun _ hs => (hc hs).2
  obtain ⟨s, hs, hmax⟩ := zorn_subset families bound
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro r hr hrp hor
  have hinsert : insert r s ∈ families := by
    constructor
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨hr, hrp⟩
      · exact hs.1 q hq
    · exact hs.2.insert fun q hq _ =>
        ⟨(hor q hq).symm (hs.1 q hq).1.1 hr.1, hor q hq⟩
  have hsub : insert r s ⊆ s := hmax hinsert (Set.subset_insert r s)
  exact (hor r (hsub (Set.mem_insert r s))).ne_of_nonzero hr.1 hr.2.1 rfl

end Wormholes.TracePairingData

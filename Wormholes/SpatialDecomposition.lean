module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Topology.ConnectedComponents

/-! # Assembly of a space from its finitely many connected components -/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open Set Topology

universe u

/-- A connected component, retaining its points as a subspace of the original space. -/
abbrev Piece (M : Type u) [TopologicalSpace M] (c : ConnectedComponents M) :=
  {x : M // ConnectedComponents.mk x = c}

variable (M : Type u) [TopologicalSpace M]

theorem piece_eq_component (x : M) :
    {y : M | ConnectedComponents.mk y = ConnectedComponents.mk x} = connectedComponent x :=
  connectedComponents_preimage_singleton

instance pieceConnected (c : ConnectedComponents M) : ConnectedSpace (Piece M c) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  change ConnectedSpace {y : M | ConnectedComponents.mk y = ConnectedComponents.mk x}
  rw [piece_eq_component]
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

theorem piece_closed (c : ConnectedComponents M) :
    IsClosed {x : M | ConnectedComponents.mk x = c} :=
  (isClosed_singleton (x := c)).preimage ConnectedComponents.continuous_coe

instance pieceCompact [CompactSpace M] (c : ConnectedComponents M) : CompactSpace (Piece M c) :=
  isCompact_iff_compactSpace.mp (piece_closed M c).isCompact

/-- Finite component spaces are discrete, without any separation assumption on `M`. -/
theorem piece_clopen [Finite (ConnectedComponents M)] (c : ConnectedComponents M) :
    IsClopen {x : M | ConnectedComponents.mk x = c} :=
  (isClopen_discrete ({c} : Set (ConnectedComponents M))).preimage
    ConnectedComponents.continuous_coe

theorem piece_openEmbedding [Finite (ConnectedComponents M)] (c : ConnectedComponents M) :
    IsOpenEmbedding (Subtype.val : Piece M c → M) :=
  (piece_clopen M c).isOpen.isOpenEmbedding_subtypeVal

/-- The canonical homeomorphism from the disjoint union of the connected components.
Use Tau Ceti's continuity results with the explicit fiber equivalence so that
both directions still compute definitionally. -/
def assemble [Finite (ConnectedComponents M)] : (Σ c, Piece M c) ≃ₜ M where
  toEquiv := Equiv.sigmaFiberEquiv ConnectedComponents.mk
  continuous_toFun := (TauCeti.connectedComponentsSigmaHomeomorph (X := M)).continuous.congr
    TauCeti.connectedComponentsSigmaHomeomorph_apply
  continuous_invFun := (TauCeti.connectedComponentsSigmaHomeomorph (X := M)).symm.continuous.congr
    TauCeti.connectedComponentsSigmaHomeomorph_symm_apply

@[simp] theorem assemble_apply [Finite (ConnectedComponents M)]
    (c : ConnectedComponents M) (x : Piece M c) : assemble M ⟨c,x⟩ = x.val := rfl

@[simp] theorem assemble_symm_apply [Finite (ConnectedComponents M)] (x : M) :
    (assemble M).symm x = ⟨ConnectedComponents.mk x,⟨x,rfl⟩⟩ := rfl

/-- Compact locally connected spaces have finitely many connected components. -/
theorem finite_connectedComponents [CompactSpace M] [LocallyConnectedSpace M] :
    Finite (ConnectedComponents M) := inferInstance

end Wormholes.Spatial

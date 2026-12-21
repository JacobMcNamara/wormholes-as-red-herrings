module

public import Wormholes.DiagramBlocks
public import Wormholes.TraceGraph
public import Wormholes.OneSlice

/-!
# Testing pairs of matrices one block at a time

Every paired matrix on a single block inserts into the star algebra
of the direct sum, allowing a global trace identity to be localized
to a rectangular block.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C) [Fintype I]

theorem one_block (i j : I) (d : MatrixPair E C i j) (hd : d ∈ diagrams.hom i j) :
    (oneSlice E i j d.1, oneSlice C i j d.2) ∈ diagrams.blocks := by
  intro k l
  change (slice (oneSlice E i j d.1) k l, slice (oneSlice C i j d.2) k l) ∈ _
  by_cases h : i ≠ k ∨ j ≠ l
  · rw [slice_oneSlice_ne _ _ _ _ _ _ h, slice_oneSlice_ne _ _ _ _ _ _ h]
    exact (diagrams.hom _ _).zero_mem
  · push Not at h
    obtain ⟨rfl,rfl⟩ := h
    rw [slice_oneSlice_self, slice_oneSlice_self]
    exact hd

theorem slice_trace (X : Total E) (Y : Total C)
    (h : ∀ a b, (a,b) ∈ diagrams.blocks → (X * a).trace = (Y * b).trace)
    (i j : I) (d : MatrixPair E C j i) (hd : d ∈ diagrams.hom j i) :
    (slice X i j * d.1).trace = (slice Y i j * d.2).trace := by
  rw [← trace_oneSlice, ← trace_oneSlice]
  exact h _ _ (diagrams.one_block j i d hd)

theorem graph :
    ∃ (A : StarSubalgebra ℂ (Total E)) (φ : A →⋆ₐ[ℂ] Total C),
      ∀ x y, (x,y) ∈ diagrams.blocks ↔ ∃ h : x ∈ A, φ ⟨x,h⟩ = y :=
  trace_graph _ diagrams.blocks_trace

end MatrixDiagrams
end Wormholes

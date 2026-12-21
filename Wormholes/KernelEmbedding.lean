module

public import Wormholes.PositiveKernel
public import Wormholes.MinimalRealization
public import Wormholes.InvariantSubspace

/-!
# The universal Hilbert space embeds as the prepared subspace

For any actual family of states having a given positive overlap kernel,
the completed universal space embeds isometrically in the ambient Hilbert
space, and its range is exactly the closed span of those states. No assertion
that this is the full state space or the full invariant subspace is made.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {I H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical embedding of a positive-kernel completion into any Hilbert
space realizing that kernel. No minimality of the target is assumed. -/
def realizationEmbedding (K : PositiveKernel I) (v : I → H)
    (hgram : ∀ i j, inner ℂ (v i) (v j) = K.value i j) :
    K.Hilbert →ₗᵢ[ℂ] H :=
  kernelRealizationIsometry K.ket v K.closure_span_ket
    (fun i j => (K.inner_ket i j).trans (hgram i j).symm)

@[simp]
theorem realizationEmbedding_ket (K : PositiveKernel I) (v : I → H)
    (hgram : ∀ i j, inner ℂ (v i) (v j) = K.value i j) (i : I) :
    realizationEmbedding K v hgram (K.ket i) = v i :=
  kernelRealizationIsometry_apply K.ket v K.closure_span_ket
    (fun i j => (K.inner_ket i j).trans (hgram i j).symm) i

/-- The universal embedding has range exactly the prepared closed subspace,
including when the latter is strictly smaller than the full Hilbert space. -/
theorem range_realizationEmbedding (K : PositiveKernel I) (v : I → H)
    (hgram : ∀ i j, inner ℂ (v i) (v j) = K.value i j) :
    (realizationEmbedding K v hgram).toLinearMap.range = preparedSubspace v := by
  let f := realizationEmbedding K v hgram
  apply le_antisymm
  · let S := (preparedSubspace v).comap f.toLinearMap
    have hspan : Submodule.span ℂ (Set.range K.ket) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (K.ket i) ∈ preparedSubspace v
      rw [realizationEmbedding_ket]
      exact (Submodule.span ℂ (Set.range v)).le_topologicalClosure
        (Submodule.subset_span ⟨i, rfl⟩)
    have hclosed : IsClosed (S : Set K.Hilbert) :=
      (Submodule.isClosed_topologicalClosure _).preimage f.continuous
    have htop : (⊤ : Submodule ℂ K.Hilbert) ≤ S := by
      simpa only [K.closure_span_ket] using
        (Submodule.span ℂ (Set.range K.ket)).topologicalClosure_minimal hspan hclosed
    rintro _ ⟨x, rfl⟩
    exact htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ K.Hilbert))
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨K.ket i, realizationEmbedding_ket K v hgram i⟩
    · exact f.isometry.isClosedEmbedding.isClosed_range

end Wormholes

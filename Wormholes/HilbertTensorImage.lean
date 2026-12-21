module

public import Wormholes.HilbertPair

/-!
# Isometric images of Hilbert tensor products

An inner-product identity suffices to extend a pairing to a linear
isometric embedding. Its image is exactly the closed linear span of the
paired vectors, including when either factor is zero.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertTensor

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem range_eq_closedSpan (u : HilbertTensor E F →ₗᵢ[ℂ] H) :
    u.toLinearMap.range =
      (Submodule.span ℂ {u (pure x y) | (x : E) (y : F)}).topologicalClosure := by
  let M := (Submodule.span ℂ {u (pure x y) | (x : E) (y : F)}).topologicalClosure
  apply le_antisymm
  · have h : Submodule.span ℂ {pure x y | (x : E) (y : F)} ≤ M.comap u.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)
    have hc : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    have ht := Submodule.topologicalClosure_minimal _ h (hc.preimage u.continuous)
    rw [pure_dense] at ht
    rintro _ ⟨z, rfl⟩
    exact ht (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ (HilbertTensor E F)))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      u.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, y, rfl⟩
    exact ⟨pure x y, rfl⟩

variable [CompleteSpace H] (p : E → F → H)
    (hg : ∀ x x' y y', inner ℂ (p x y) (p x' y') = inner ℂ x x' * inner ℂ y y')

/-- The isometric inclusion specified by a Gram identity. -/
def inclusion : HilbertTensor E F →ₗᵢ[ℂ] H :=
  kernelRealizationIsometry (fun d : E × F => pure d.1 d.2)
    (fun d : E × F => p d.1 d.2)
    (by rw [pure_range, pure_dense]) (fun _ _ => by rw [pure_inner, hg])

@[simp] theorem inclusion_pure (x : E) (y : F) : inclusion p hg (pure x y) = p x y :=
  kernelRealizationIsometry_apply (fun d : E × F => pure d.1 d.2)
    (fun d : E × F => p d.1 d.2)
    (by rw [pure_range, pure_dense]) (fun _ _ => by rw [pure_inner, hg]) (x, y)

end Wormholes.HilbertTensor

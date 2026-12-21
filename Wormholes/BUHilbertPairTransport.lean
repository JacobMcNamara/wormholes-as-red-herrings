module

public import Wormholes.HilbertPair

/-!
# Transport of a Hilbert tensor factorization

Linear isometric equivalences on the two inputs and the output preserve
the product inner product and the density of the span of pure tensors.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertPair

variable {E F H E' F' H' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  (p : HilbertPair E F H) (a : E' ≃ₗᵢ[ℂ] E) (b : F' ≃ₗᵢ[ℂ] F) (c : H ≃ₗᵢ[ℂ] H')

/-- Pull back the two tensor factors and push forward their product. -/
def transport : HilbertPair E' F' H' where
  pure := (c.toContinuousLinearEquiv.toContinuousLinearMap.postcomp F').comp
    (p.pure.bilinearComp a.toContinuousLinearEquiv.toContinuousLinearMap
      b.toContinuousLinearEquiv.toContinuousLinearMap)
  pure_inner x x' y y' := by
    change inner ℂ (c (p.pure (a x) (b y))) (c (p.pure (a x') (b y'))) = _
    rw [c.inner_map_map, p.pure_inner, a.inner_map_map, b.inner_map_map]
  pure_dense := by
    let M := (Submodule.span ℂ
      {c (p.pure (a x) (b y)) | (x : E') (y : F')}).topologicalClosure
    have hs : Submodule.span ℂ {p.pure x y | (x : E) (y : F)} ≤
        M.comap c.toLinearEquiv.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨x, rfl⟩ := a.surjective x
      obtain ⟨y, rfl⟩ := b.surjective y
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)
    have hc : IsClosed (M.comap c.toLinearEquiv.toLinearMap : Set H) :=
      (Submodule.isClosed_topologicalClosure _).preimage c.continuous
    have ht := (Submodule.span ℂ {p.pure x y | (x : E) (y : F)}).topologicalClosure_minimal hs hc
    rw [p.pure_dense] at ht
    change M = ⊤
    apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨x, rfl⟩ := c.surjective z
    exact ht (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))

@[simp] theorem transport_pure (x : E') (y : F') :
    (p.transport a b c).pure x y = c (p.pure (a x) (b y)) := rfl

end Wormholes.HilbertPair

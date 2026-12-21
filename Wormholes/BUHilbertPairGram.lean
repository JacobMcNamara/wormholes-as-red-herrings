module

public import Wormholes.HilbertPair
public import Wormholes.GramBilinear

/-!
# Hilbert factorizations specified on two generating families

The product Gram identity extends the prescribed values to a continuous
bilinear map. Totality in the output space gives density of the span of
its pure tensors. To intertwine such a map it suffices to check the two
generating families.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertPair

variable {ι κ E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (u : ι → E) (v : κ → F) (p : ι → κ → G)
  (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
  (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
  (hgram : ∀ i i' j j', inner ℂ (p i j) (p i' j') =
    inner ℂ (u i) (u i') * inner ℂ (v j) (v j'))
  (htotal : ∀ z : G, (∀ i j, inner ℂ (p i j) z = 0) → z = 0)

/-- Extend the prescribed product on two densely spanning families. -/
def ofGram : HilbertPair E F G where
  pure := (exists_bilinear_of_gram u v p hu hv hgram).choose
  pure_inner := (exists_bilinear_of_gram u v p hu hv hgram).choose_spec.2
  pure_dense := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_bot]
    apply htotal z
    intro i j
    apply (Submodule.mem_orthogonal _ z).mp hz
    exact Submodule.subset_span
      ⟨u i, v j, (exists_bilinear_of_gram u v p hu hv hgram).choose_spec.1 i j⟩

@[simp] theorem ofGram_pure (i : ι) (j : κ) :
    (ofGram u v p hu hv hgram htotal).pure (u i) (v j) = p i j :=
  (exists_bilinear_of_gram u v p hu hv hgram).choose_spec.1 i j

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- An intertwining identity on the generators holds on both full spaces. -/
theorem ofGram_ext (q : HilbertPair X Y Z) (f : E →L[ℂ] X) (g : F →L[ℂ] Y) (h : G →L[ℂ] Z)
    (hgen : ∀ i j, h (p i j) = q.pure (f (u i)) (g (v j))) (x : E) (y : F) :
    h ((ofGram u v p hu hv hgram htotal).pure x y) = q.pure (f x) (g y) := by
  have he : (h.postcomp F).comp (ofGram u v p hu hv hgram htotal).pure =
      q.pure.bilinearComp f g := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hu)
    rintro _ ⟨i, rfl⟩
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hv)
    rintro _ ⟨j, rfl⟩
    change h ((ofGram u v p hu hv hgram htotal).pure (u i) (v j)) =
      q.pure (f (u i)) (g (v j))
    rw [ofGram_pure, hgen]
  exact congrArg (fun k : E →L[ℂ] F →L[ℂ] Z => k x y) he

end Wormholes.HilbertPair

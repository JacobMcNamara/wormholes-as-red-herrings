module

public import HilbertSum.Antiunitary
public import HilbertSum.AntiunitaryTransport
public import HilbertKernel.MinimalRealization

/-!
# Extending reversed Gram data to an antiunitary

Take Hilbert coordinates on F and conjugate the coordinates of the
second family. Its Gram matrix then agrees with that of the first.
After linear extension, applying the inverse coordinate antiunitary
gives an antiunitary E → F taking each xᵢ to yᵢ.
-/

public section

open HilbertSum

namespace HilbertKernel

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

/-- Total families with reversed Gram matrices are related by an antiunitary. -/
theorem exists_antiunitary_of_gram (x : ι → E) (y : ι → F)
    (hx : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤)
    (hy : (Submodule.span ℂ (Set.range y)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (y i) (y j) = inner ℂ (x j) (x i)) :
    ∃ e : E ≃ₗᵢ⋆[ℂ] F, ∀ i, e (x i) = y i := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ F
  let c : F ≃ₗᵢ⋆[ℂ] lp (fun _ : I => ℂ) 2 :=
    b.repr.trans (lpAntiunitary fun _ => starₗᵢ ℂ)
  have hg (i j : ι) : inner ℂ (x i) (x j) = inner ℂ ((c ∘ y) i) ((c ∘ y) j) := by
    rw [Function.comp_apply, Function.comp_apply, antiunitary_inner_map, hgram]
  let f : E →ₗᵢ⋆[ℂ] F := c.symm.toLinearIsometry.comp (TauCeti.linearIsometryOfInnerEq hx hg)
  have hf (i : ι) : f (x i) = y i := by
    change c.symm (TauCeti.linearIsometryOfInnerEq hx hg (x i)) = y i
    rw [TauCeti.linearIsometryOfInnerEq_apply]
    exact c.symm_apply_apply _
  have hsurj := surjective_of_total_range f y hy (fun i => ⟨x i, hf i⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective f hsurj, hf⟩

end HilbertKernel

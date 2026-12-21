module

public import WStar.Duality

/-!
# Testing normal linear maps on a dense family

A common continuous linear parametrization reduces equality on its
range to equality on the image of any total subset of the domain.
-/

@[expose] public noncomputable section

namespace WStar.Duality

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Norm Y]
  {j : Duality X} {d : Duality Y} {u v : X →ₗ[ℂ] Y}
  (hu : j.Normal d u) (hv : j.Normal d v)

include hu hv in
theorem Normal.eq_of_dense_span (a : E →L[ℂ] X) {s : Set E}
    (hs : Dense (Submodule.span ℂ s : Set E)) (he : ∀ x ∈ s, u (a x) = v (a x))
    (x : E) : u (a x) = v (a x) := by
  have hc := j.continuous_weak.comp a.continuous
  unfold Normal at hu hv
  refine closure_minimal (t := {z | u (a z) = v (a z)}) ?_ ?_ (hs x)
  swap
  · have e := isClosed_eq (hu.comp hc) (hv.comp hc)
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
      using e
  · intro z hz
    change z ∈ Submodule.span ℂ s at hz
    change u (a z) = v (a z)
    induction hz using Submodule.span_induction with
    | mem z hz => exact he z hz
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul r x _ hx => simp only [map_smul, hx]

end WStar.Duality

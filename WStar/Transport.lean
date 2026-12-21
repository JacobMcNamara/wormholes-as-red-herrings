module

public import WStar.Normal

/-!
# Normality tested on matrix coefficients of isometric representations

A bounded map which pulls matrix coefficients back to matrix coefficients
has a preadjoint. Here the original Banach spaces can be given by abstract
presentations, with explicit isometries to their concrete operator images.
-/

@[expose] public noncomputable section

open InnerProductSpace

namespace WStar.OperatorPredual

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {I J : Type*} {H K : I → Type*} {V W : J → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℂ (W j)]
  (E : Submodule ℂ (Family H K)) (F : Submodule ℂ (Family V W))
  (e : A ≃ₗᵢ[ℂ] E) (f : B ≃ₗᵢ[ℂ] F)
  (L : A →L[ℂ] B)
  (h : ∀ (j : J) (x : V j) (y : W j), ∃ (i : I) (z : H i) (v : K i),
    ∀ T, inner ℂ y ((f (L T)).val j x) = inner ℂ v ((e T).val i z))

include h in
/-- Continuity in every weak-star family follows by pulling coefficients back. -/
theorem continuous_evaluate_transport {D : Type*} [TopologicalSpace D] {g : D → A}
    (hg : Continuous fun t => StrongDual.toWeakDual (evaluate E (e (g t)))) :
    Continuous fun t => StrongDual.toWeakDual (evaluate F (f (L (g t)))) := by
  let U : E →L[ℂ] F := f.toLinearIsometry.toContinuousLinearMap.comp
    (L.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  have hU : ∀ j x y, (coefficient F j x y).comp U ∈ space E := by
    intro j x y
    obtain ⟨i,z,v,he⟩ := h j x y
    have hEq : (coefficient F j x y).comp U = coefficient E i z v := by
      apply ContinuousLinearMap.ext
      intro T
      change inner ℂ y ((f (L (e.symm T))).val j x) = inner ℂ v (T.val i z)
      rw [he, LinearIsometryEquiv.apply_symm_apply]
    rw [hEq]
    exact (matrixCoeff E i z v).property
  have hcont := continuous_evaluate_map E F U hU (f := fun t => e (g t)) hg
  have hcomp (t : D) : U (e (g t)) = f (L (g t)) := by
    change f (L (e.symm (e (g t)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  simpa only [hcomp] using hcont

end WStar.OperatorPredual

module

import HilbertKernel

/-! # Total realizations and conjugations determined by Gram data -/

open HilbertKernel
open scoped ComplexOrder

/-- The canonical realization of a positive matrix agrees with any
specified total realization, even for linearly dependent vectors. -/
example {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {k : ι → ι → ℂ} (hk : Matrix.PosSemidef k)
    (v : ι → H) (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (h : ∀ i j, inner ℂ (v i) (v j) = k i j) :
    let K := PositiveKernel.ofPosSemidef hk
    ∃! U : K.Hilbert ≃ₗᵢ[ℂ] H, ∀ i, U (K.ket i) = v i := by
  let K := PositiveKernel.ofPosSemidef hk
  exact existsUnique_minimalRealizationEquiv K.ket v K.closure_span_ket hv
    (fun i j => (K.inner_ket i j).trans (h i j).symm)

/-- A total family with real Gram matrix is fixed by a conjugation. -/
example {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ι → H) (hx : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤)
    (h : ∀ i j, inner ℂ (x i) (x j) = inner ℂ (x j) (x i)) :
    ∃ c : H ≃ₗᵢ⋆[ℂ] H, Function.Involutive c ∧ ∀ i, c (x i) = x i := by
  obtain ⟨c, hc⟩ := exists_antiunitary_of_gram x x hx hx h
  let U : H ≃ₗᵢ[ℂ] H := c.trans c
  have he : U.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hx)
    rintro _ ⟨i, rfl⟩
    change c (c (x i)) = x i
    rw [hc, hc]
  exact ⟨c, fun y => DFunLike.congr_fun he y, hc⟩

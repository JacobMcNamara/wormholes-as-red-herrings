module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Uniqueness of a minimal Hilbert-space realization of a kernel

Two families with identical Gram kernels and dense linear spans determine a
unique complex-linear isometry equivalence of their ambient Hilbert spaces.

The extension uses only completeness of the target. Totality of the
second family and completeness of the source give surjectivity.
-/

@[expose] public section

namespace HilbertKernel

/-- A linear or conjugate-linear isometry from a complete space is onto if
its range contains a family with dense span. -/
theorem surjective_of_total_range {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {σ : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomSurjective σ]
    (f : E →ₛₗᵢ[σ] F) (y : ι → F)
    (hy : (Submodule.span ℂ (Set.range y)).topologicalClosure = ⊤)
    (h : ∀ i, ∃ x, f x = y i) : Function.Surjective f := by
  have hspan : Submodule.span ℂ (Set.range y) ≤ f.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  have htop := (Submodule.span ℂ (Set.range y)).topologicalClosure_minimal hspan
    f.isometry.isClosedEmbedding.isClosed_range
  rw [hy] at htop
  exact fun z => htop (Submodule.mem_top (x := z))

variable {I H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Equality of a family's Gram kernel determines the norms of all finite
linear combinations. -/
theorem linearCombination_norm_eq_of_gram_eq
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j))
    (c : I →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ v₁ c‖ = ‖Finsupp.linearCombination ℂ v₂ c‖ :=
  Finsupp.norm_linearCombination_eq_of_inner_eq c hgram

/-- Minimality expressed using a closed span is equivalent to density of the
finite-linear-combination map. -/
theorem denseRange_linearCombination_of_closedSpan_eq_top
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (v : I → H)
    (hspan : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  change Dense (Set.range (Finsupp.linearCombination ℂ v))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hspan

/-- The isometric extension from a minimal first realization to any complete
second realization with the same Gram kernel. -/
noncomputable def kernelRealizationIsometry
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hspan₁ : (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j)) :
    H₁ →ₗᵢ[ℂ] H₂ :=
  TauCeti.linearIsometryOfInnerEq hspan₁ hgram

omit [CompleteSpace H₁] in
@[simp]
theorem kernelRealizationIsometry_apply
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hspan₁ : (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j))
    (i : I) :
    kernelRealizationIsometry v₁ v₂ hspan₁ hgram (v₁ i) = v₂ i :=
  TauCeti.linearIsometryOfInnerEq_apply hspan₁ hgram i

/-- Minimality of the second realization makes the kernel isometry surjective. -/
theorem kernelRealizationIsometry_surjective
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hspan₁ : (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤)
    (hspan₂ : (Submodule.span ℂ (Set.range v₂)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j)) :
    Function.Surjective (kernelRealizationIsometry v₁ v₂ hspan₁ hgram) :=
  surjective_of_total_range _ v₂ hspan₂
    (fun i => ⟨v₁ i, kernelRealizationIsometry_apply v₁ v₂ hspan₁ hgram i⟩)

/-- Minimal realizations of the same Gram kernel admit a unique unitary
identification carrying each named state to the corresponding named state. -/
theorem existsUnique_minimalRealizationEquiv
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hspan₁ : (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤)
    (hspan₂ : (Submodule.span ℂ (Set.range v₂)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j)) :
    ∃! U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ i, U (v₁ i) = v₂ i := by
  let f := kernelRealizationIsometry v₁ v₂ hspan₁ hgram
  let U := LinearIsometryEquiv.ofSurjective f
    (kernelRealizationIsometry_surjective v₁ v₂ hspan₁ hspan₂ hgram)
  have hU : ∀ i, U (v₁ i) = v₂ i := by
    intro i
    exact kernelRealizationIsometry_apply v₁ v₂ hspan₁ hgram i
  refine ⟨U, hU, ?_⟩
  intro V hV
  have heq := TauCeti.eq_linearIsometryOfInnerEq hspan₁ hgram
    (L := V.toLinearIsometry) hV
  ext x
  exact DFunLike.congr_fun heq x

end HilbertKernel

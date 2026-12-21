module

public import Mathlib
public import HilbertKernel.MinimalRealization

/-! Compatibility for the analytic uniqueness theorem. In the application,
preparations may span only the invariant sector of the Hilbert space. -/

public section

namespace Wormholes

export HilbertKernel (linearCombination_norm_eq_of_gram_eq
  denseRange_linearCombination_of_closedSpan_eq_top kernelRealizationIsometry
  kernelRealizationIsometry_apply kernelRealizationIsometry_surjective
  existsUnique_minimalRealizationEquiv)

/-- The original equation for extension on finite linear combinations.
The Tau Ceti isometry is uniquely determined by its values on the generators. -/
theorem kernelRealizationIsometry.eq_1
    {I H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (v₁ : I → H₁) (v₂ : I → H₂)
    (hspan₁ : (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤)
    (hgram : ∀ i j, inner ℂ (v₁ i) (v₁ j) = inner ℂ (v₂ i) (v₂ j)) :
    kernelRealizationIsometry v₁ v₂ hspan₁ hgram =
      (Finsupp.linearCombination ℂ v₂).extendOfIsometry
        (denseRange_linearCombination_of_closedSpan_eq_top v₁ hspan₁)
        (fun c => (linearCombination_norm_eq_of_gram_eq v₁ v₂ hgram c).symm) := by
  symm
  apply TauCeti.eq_linearIsometryOfInnerEq hspan₁ hgram
  intro i
  simpa using LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v₂)
    (denseRange_linearCombination_of_closedSpan_eq_top v₁ hspan₁)
    (fun c => (linearCombination_norm_eq_of_gram_eq v₁ v₂ hgram c).symm)
    (Finsupp.single i 1)

end Wormholes

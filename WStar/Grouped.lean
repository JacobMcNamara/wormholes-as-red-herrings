module

public import WStar.Predual
public import HilbertSum.Diagonal

/-!
# Coefficients on grouped Hilbert sums

Repeated labels are allowed. Absolute summability is in the Banach predual,
so no boundedness assumption on the tested net is required.
-/

@[expose] public noncomputable section

namespace WStar

namespace OperatorPredual

variable {I : Type*} {H K : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  (E : Submodule ℂ (Family H K))
  {ι : Type*} (ρ : ι → I) (x : lp (fun i => H (ρ i)) 2) (y : lp (fun i => K (ρ i)) 2)

/-- The coefficient series indexed by a grouped Hilbert sum converges
absolutely in the coefficient predual, including for repeated labels. -/
theorem summable_grouped_coefficients :
    Summable (fun i => matrixCoeff E (ρ i) (x i) (y i)) := by
  exact HilbertSum.summable_of_lp_bound _ x y
    (fun i => matrixCoeff_norm_le E (ρ i) (x i) (y i))

/-- Recognize a predual functional by its grouped coefficient formula. -/
theorem grouped_coefficient_mem (ψ : StrongDual ℂ E)
    (h : ∀ f : E, ψ f = ∑' i, inner ℂ (y i) (f.val (ρ i) (x i))) :
    ψ ∈ space E := by
  let z : space E := ∑' i, matrixCoeff E (ρ i) (x i) (y i)
  have he : ψ = z.val := by
    apply ContinuousLinearMap.ext
    intro f
    rw [h]
    exact ((evaluate E f).map_tsum (summable_grouped_coefficients E ρ x y)).symm
  exact he.symm ▸ z.property

end OperatorPredual
end WStar

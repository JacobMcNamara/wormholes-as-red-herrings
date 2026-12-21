module

public import Wormholes.PositiveKernel

/-!
# Positivity of a family of actual Hilbert-space states

The overlap kernel of any family of vectors is reflection positive. Applied
to states prepared by a unitary QFT, this is the analytic step in Section 4.2
showing that its partition function is reflection positive. Identifying the
overlaps with evaluations on glued manifolds requires the QFT's functoriality
and dagger compatibility, which are not asserted or constructed here.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every family of vectors supplies a positive Gram kernel. -/
def stateKernel (v : I → H) : PositiveKernel I where
  value i j := inner ℂ (v i) (v j)
  hermitian i j := by
    simpa only [RCLike.star_def] using inner_conj_symm (𝕜 := ℂ) (v j) (v i)
  nonneg c := by
    have h := inner_self_nonneg (𝕜 := ℂ) (x := c.sum fun i a => a • v i)
    simp only [Finsupp.sum_inner] at h
    simp only [Finsupp.inner_sum] at h
    simpa only [inner_smul_left, inner_smul_right, RCLike.star_def,
      mul_assoc, mul_left_comm, RCLike.re_eq_complex_re] using h

@[simp]
theorem stateKernel_value (v : I → H) (i j : I) :
    (stateKernel v).value i j = inner ℂ (v i) (v j) := rfl

end Wormholes

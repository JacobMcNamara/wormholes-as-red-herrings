module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Contraction of a state with a vector in either tensor factor

Let w ∈ E and write x ⊗ u for the given bilinear map H × K → E.
The two conjugate-linear maps J_w ∶ H → K and K_w ∶ K → H satisfy

    ⟨u, J_w x⟩ = ⟨x ⊗ u, w⟩ = ⟨x, K_w u⟩.

The tensor product inner product gives the norm estimates. Later
w will be the cylinder state |C_A(t)⟩.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {H K E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (pure : H →L[ℂ] K →L[ℂ] E)

/-- Contraction in the first input, continuous and linear in the ket. -/
def ketJ : E →L[ℂ] H →L⋆[ℂ] K :=
  let a : (K →L[ℂ] E) ≃ₗᵢ⋆[ℂ] E →L[ℂ] K := ContinuousLinearMap.adjoint
  (a.toContinuousLinearEquiv.toContinuousLinearMap.comp pure).flip

/-- Contraction in the second input, continuous and linear in the ket. -/
def ketK : E →L[ℂ] K →L⋆[ℂ] H :=
  ketJ pure.flip

omit [CompleteSpace H] in
theorem ketJ_apply (w : E) (x : H) :
    ketJ pure w x = ContinuousLinearMap.adjoint (pure x) w := rfl

omit [CompleteSpace K] in
theorem ketK_apply (w : E) (u : K) :
    ketK pure w u = ContinuousLinearMap.adjoint (pure.flip u) w := rfl

omit [CompleteSpace H] in
theorem inner_ketJ (w : E) (x : H) (u : K) :
    inner ℂ u (ketJ pure w x) = inner ℂ (pure x u) w :=
  (pure x).adjoint_inner_right u w

omit [CompleteSpace K] in
theorem inner_ketK (w : E) (x : H) (u : K) :
    inner ℂ x (ketK pure w u) = inner ℂ (pure x u) w :=
  inner_ketJ pure.flip w u x

theorem ket_compat (w : E) (x : H) (u : K) :
    inner ℂ u (ketJ pure w x) = inner ℂ x (ketK pure w u) :=
  (inner_ketJ pure w x u).trans (inner_ketK pure w x u).symm

variable (hpure : ∀ (x : H) (u : K) (y : H) (v : K),
  inner ℂ (pure x u) (pure y v) = inner ℂ x y * inner ℂ u v)

include hpure

omit [CompleteSpace H] in
theorem ketJ_norm_le (w : E) : ‖ketJ pure w‖ ≤ ‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hbound : ‖pure x‖ ≤ ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_norm, mul_pow] using congrArg norm (hpure x u x u)
  rw [ketJ_apply]
  apply ((ContinuousLinearMap.adjoint (pure x)).le_opNorm w).trans
  rw [LinearIsometryEquiv.norm_map, mul_comm ‖w‖]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

omit [CompleteSpace K] in
theorem ketK_norm_le (w : E) : ‖ketK pure w‖ ≤ ‖w‖ :=
  ketJ_norm_le pure.flip (fun u x v y => (hpure x u y v).trans (mul_comm _ _)) w

omit [CompleteSpace H] in
theorem ketJ_pure (y : H) (v : K) (x : H) :
    ketJ pure (pure y v) x = inner ℂ x y • v := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_ketJ, hpure, inner_smul_right]

omit [CompleteSpace K] in
theorem ketK_pure (y : H) (v : K) (u : K) :
    ketK pure (pure y v) u = inner ℂ u v • y := by
  apply ext_inner_left ℂ
  intro x
  rw [inner_ketK, hpure, inner_smul_right, mul_comm]

end Wormholes

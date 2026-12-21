module
public import Wormholes.PositiveKernel
public import Mathlib

/-!
# Double folding and the trace inequality (Appendix B.1)

The two unsummed gluing patterns of Figure 18 give product Gram matrices
and a crossed overlap. We derive the estimate on *arbitrary* finite complex
superpositions. In particular no bound on composition is assumed.
-/

@[expose] public noncomputable section

namespace Wormholes
open scoped ComplexConjugate

variable {I J E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The second incoming bordism is conjugated in the folded diagram. -/
def foldSum (u : I → J → E) (c : I →₀ ℂ) (d : J →₀ ℂ) : E :=
  c.sum fun i a => d.sum fun j b => (a * star b) • u i j

/-- Expanding the inner product and exchanging the two copies of the
second index implements the crossing in the folded diagram. -/
theorem foldSum_inner (u w : I → J → E) (c : I →₀ ℂ) (d : J →₀ ℂ) :
    inner ℂ (foldSum u c d) (foldSum w c d) =
      c.sum fun i a => c.sum fun k x => d.sum fun j b => d.sum fun l y =>
        star (a * b) * (x * y) * inner ℂ (u i l) (w k j) := by
  unfold foldSum
  simp only [Finsupp.sum_inner]
  simp only [Finsupp.inner_sum]
  apply Finsupp.sum_congr
  intro i _
  rw [Finsupp.sum_comm d c]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.sum_comm d d]
  apply Finsupp.sum_congr
  intro j _
  apply Finsupp.sum_congr
  intro l _
  simp only [inner_smul_left, inner_smul_right, RCLike.star_def, map_mul,
    starRingEnd_self_apply]
  ring

theorem foldSum_norm (K : PositiveKernel I) (L : PositiveKernel J)
    (u : I → J → E)
    (hu : ∀ i j k l, inner ℂ (u i j) (u k l) = K.value i k * L.value l j)
    (c : I →₀ ℂ) (d : J →₀ ℂ) :
    ‖foldSum u c d‖ = ‖K.embed c‖ * ‖L.embed d‖ := by
  have he : inner ℂ (foldSum u c d) (foldSum u c d) =
      inner ℂ (K.embed c) (K.embed c) * inner ℂ (L.embed d) (L.embed d) := by
    rw [foldSum_inner, K.inner_embed, L.inner_embed]
    unfold PositiveKernel.pairing
    simp only [Finsupp.sum_mul]
    simp only [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro i _
    apply Finsupp.sum_congr
    intro k _
    apply Finsupp.sum_congr
    intro j _
    apply Finsupp.sum_congr
    intro l _
    rw [hu, star_mul]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, mul_pow] using congrArg norm he

/-- Cauchy–Schwarz in the four-boundary space yields the composition
inequality for arbitrary superpositions from the three label-level identities.
The two folded families are indexed by the same pair of bordisms. -/
theorem traceInequality (K : PositiveKernel I) (L : PositiveKernel J)
    (v : I → J → F) (u w : I → J → E)
    (hu : ∀ i j k l, inner ℂ (u i j) (u k l) = K.value i k * L.value l j)
    (hw : ∀ i j k l, inner ℂ (w i j) (w k l) = K.value i k * L.value l j)
    (hcross : ∀ i j k l, inner ℂ (u i j) (w k l) = inner ℂ (v i l) (v k j))
    (c : I →₀ ℂ) (d : J →₀ ℂ) :
    ‖c.sum (fun i a => d.sum fun j b => (a*b) • v i j)‖ ≤ ‖K.embed c‖ * ‖L.embed d‖ := by
  let z := c.sum fun i a => d.sum fun j b => (a*b) • v i j
  have he : inner ℂ z z = inner ℂ (foldSum u c d) (foldSum w c d) := by
    rw [foldSum_inner]
    unfold z
    simp only [Finsupp.sum_inner]
    simp only [Finsupp.inner_sum]
    apply Finsupp.sum_congr
    intro i _
    rw [Finsupp.sum_comm d c]
    simp only [hcross, inner_smul_left, inner_smul_right, RCLike.star_def, mul_assoc, mul_left_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (foldSum u c d) (foldSum w c d)
  rw [← he, foldSum_norm K L u hu, foldSum_norm K L w hw] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, norm_mul, sq, z] using h

end Wormholes

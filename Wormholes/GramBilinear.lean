module

public import Wormholes.MinimalRealization
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuous bilinear extension from product Gram data

A prescribed tensor on two densely spanning families extends to a
continuous bilinear map when its Gram kernel is the product kernel.
The extension preserves product inner products on all vectors.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v w₁ w₂ w₃

variable {ι : Type u} {κ : Type v} {E : Type w₁} {F : Type w₂} {G : Type w₃}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem bilinear_sum_inner_of_gram (e : ι → E) (f : κ → F) (g : ι → κ → G)
    (hg : ∀ i j a b, inner ℂ (g i a) (g j b) =
      inner ℂ (e i) (e j) * inner ℂ (f a) (f b))
    (c c' : ι →₀ ℂ) (d d' : κ →₀ ℂ) :
    inner ℂ (c.sum fun i a => d.sum fun j b => (a * b) • g i j)
      (c'.sum fun i a => d'.sum fun j b => (a * b) • g i j) =
      inner ℂ (Finsupp.linearCombination ℂ e c) (Finsupp.linearCombination ℂ e c') *
        inner ℂ (Finsupp.linearCombination ℂ f d) (Finsupp.linearCombination ℂ f d') := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner]
  simp only [Finsupp.inner_sum]
  simp only [Finsupp.sum_mul]
  simp only [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro i _
  rw [Finsupp.sum_comm d c']
  apply Finsupp.sum_congr
  intro j _
  apply Finsupp.sum_congr
  intro a _
  apply Finsupp.sum_congr
  intro b _
  simp only [inner_smul_left, inner_smul_right, hg, map_mul]
  ring

/-- Product Gram data on two densely spanning families determine a continuous
bilinear map with product inner products. Only the target must be complete. -/
theorem exists_bilinear_of_gram [CompleteSpace G]
    (e : ι → E) (f : κ → F) (g : ι → κ → G)
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤)
    (hg : ∀ i j a b, inner ℂ (g i a) (g j b) =
      inner ℂ (e i) (e j) * inner ℂ (f a) (f b)) :
    ∃ p : E →L[ℂ] F →L[ℂ] G,
      (∀ i a, p (e i) (f a) = g i a) ∧
      ∀ x y z w, inner ℂ (p x z) (p y w) = inner ℂ x y * inner ℂ z w := by
  let ec := Finsupp.linearCombination ℂ e
  let fc := Finsupp.linearCombination ℂ f
  have hde : DenseRange ec := denseRange_linearCombination_of_closedSpan_eq_top e he
  have hdf : DenseRange fc := denseRange_linearCombination_of_closedSpan_eq_top f hf
  let B : (ι →₀ ℂ) →ₗ[ℂ] (κ →₀ ℂ) →ₗ[ℂ] G :=
    Finsupp.linearCombination ℂ (fun i => Finsupp.linearCombination ℂ (g i))
  have B_apply (c : ι →₀ ℂ) (d : κ →₀ ℂ) :
      B c d = c.sum (fun i a => d.sum fun j b => (a * b) • g i j) := by
    simp [B, Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul]
  have B_inner (c c' : ι →₀ ℂ) (d d' : κ →₀ ℂ) :
      inner ℂ (B c d) (B c' d') = inner ℂ (ec c) (ec c') * inner ℂ (fc d) (fc d') := by
    rw [B_apply, B_apply]
    exact bilinear_sum_inner_of_gram e f g hg c c' d d'
  have B_norm (c : ι →₀ ℂ) (d : κ →₀ ℂ) : ‖B c d‖ = ‖ec c‖ * ‖fc d‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_norm, mul_pow] using congrArg norm (B_inner c c d d)
  have hB (c : ι →₀ ℂ) (d : κ →₀ ℂ) : ‖B c d‖ ≤ ‖ec c‖ * ‖fc d‖ :=
    (B_norm c d).le
  let q (c : ι →₀ ℂ) : F →L[ℂ] G := (B c).extendOfNorm fc
  have q_apply (c : ι →₀ ℂ) (d : κ →₀ ℂ) : q c (fc d) = B c d :=
    LinearMap.extendOfNorm_eq hdf ⟨‖ec c‖, hB c⟩ d
  have q_norm (c : ι →₀ ℂ) : ‖q c‖ ≤ ‖ec c‖ :=
    LinearMap.opNorm_extendOfNorm_le hdf (norm_nonneg _) (hB c)
  let qlin : (ι →₀ ℂ) →ₗ[ℂ] (F →L[ℂ] G) :=
    { toFun := q
      map_add' := by
        intro c c'
        apply DFunLike.ext'
        apply hdf.equalizer (q (c + c')).continuous (q c + q c').continuous
        funext d
        simp [q_apply, map_add]
      map_smul' := by
        intro a c
        apply DFunLike.ext'
        apply hdf.equalizer (q (a • c)).continuous (a • q c).continuous
        funext d
        simp [q_apply, map_smul] }
  have hq (c : ι →₀ ℂ) : ‖qlin c‖ ≤ 1 * ‖ec c‖ := by
    simpa only [one_mul, qlin, LinearMap.coe_mk, AddHom.coe_mk] using q_norm c
  let p : E →L[ℂ] F →L[ℂ] G := qlin.extendOfNorm ec
  have p_apply (c : ι →₀ ℂ) (d : κ →₀ ℂ) : p (ec c) (fc d) = B c d := by
    have hp : p (ec c) = q c := LinearMap.extendOfNorm_eq hde ⟨1, hq⟩ c
    rw [hp, q_apply]
  refine ⟨p, ?_, ?_⟩
  · intro i a
    simpa [ec, fc, B] using p_apply (Finsupp.single i 1) (Finsupp.single a 1)
  · intro x y z w
    refine hde.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro c c'
    refine hdf.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ z w
    intro d d'
    rw [p_apply, p_apply]
    exact B_inner c c' d d'

end Wormholes

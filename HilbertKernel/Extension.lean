module

public import HilbertKernel.PositiveKernel
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Extending a bounded bilinear operation on kernel vectors

A product-norm bound on finite sums is the input to the extension.
Applying Mathlib's linear extension theorem in each variable gives a
continuous bilinear contraction between the completed spaces.
-/

public noncomputable section

namespace Wormholes.PositiveKernel

universe u v w

variable {I : Type u} {J : Type v} {F : Type w}
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- An explicit scalar instance avoids ambiguous normed-field inference in iterated
spaces of continuous linear maps. It is the existing completion normed-space structure. -/
instance hilbertNormedSpace (K : PositiveKernel I) : NormedSpace ℂ K.Hilbert := inferInstance

/-- A bilinear operation on preparation vectors with the product-norm estimate
extends to a continuous bilinear contraction on the two completed state spaces. -/
theorem exists_bilinear_extension (K : PositiveKernel I) (L : PositiveKernel J)
    (f : I → J → F)
    (h : ∀ (c : I →₀ ℂ) (d : J →₀ ℂ),
      ‖c.sum (fun i a => d.sum fun j b => (a * b) • f i j)‖ ≤
        ‖K.embed c‖ * ‖L.embed d‖) :
    ∃ T : K.Hilbert →L[ℂ] L.Hilbert →L[ℂ] F,
      (∀ i j, T (K.ket i) (L.ket j) = f i j) ∧ ‖T‖ ≤ 1 := by
  let B : (I →₀ ℂ) →ₗ[ℂ] (J →₀ ℂ) →ₗ[ℂ] F :=
    Finsupp.linearCombination ℂ (fun i => Finsupp.linearCombination ℂ (f i))
  have B_apply (c : I →₀ ℂ) (d : J →₀ ℂ) :
      B c d = c.sum (fun i a => d.sum fun j b => (a * b) • f i j) := by
    simp [B, Finsupp.linearCombination_apply, Finsupp.smul_sum,
      smul_smul]
  have hB (c : I →₀ ℂ) (d : J →₀ ℂ) :
      ‖B c d‖ ≤ ‖K.embed c‖ * ‖L.embed d‖ := by
    rw [B_apply]
    exact h c d
  let R (c : I →₀ ℂ) : L.Hilbert →L[ℂ] F := (B c).extendOfNorm L.embed
  have R_apply (c : I →₀ ℂ) (d : J →₀ ℂ) : R c (L.embed d) = B c d :=
    LinearMap.extendOfNorm_eq L.denseRange_embed ⟨‖K.embed c‖, hB c⟩ d
  have R_norm (c : I →₀ ℂ) : ‖R c‖ ≤ ‖K.embed c‖ :=
    LinearMap.opNorm_extendOfNorm_le L.denseRange_embed (norm_nonneg _) (hB c)
  let Rlin : (I →₀ ℂ) →ₗ[ℂ] (L.Hilbert →L[ℂ] F) :=
    { toFun := R
      map_add' := by
        intro c c'
        apply DFunLike.ext'
        apply L.denseRange_embed.equalizer (R (c + c')).continuous ((R c + R c').continuous)
        funext d
        simp [R_apply, map_add]
      map_smul' := by
        intro a c
        apply DFunLike.ext'
        apply L.denseRange_embed.equalizer (R (a • c)).continuous ((a • R c).continuous)
        funext d
        simp [R_apply, map_smul] }
  have hR (c : I →₀ ℂ) : ‖Rlin c‖ ≤ 1 * ‖K.embed c‖ := by
    simpa only [one_mul, Rlin, LinearMap.coe_mk, AddHom.coe_mk] using R_norm c
  let T : K.Hilbert →L[ℂ] L.Hilbert →L[ℂ] F := Rlin.extendOfNorm K.embed
  have T_apply (c : I →₀ ℂ) : T (K.embed c) = R c :=
    LinearMap.extendOfNorm_eq K.denseRange_embed ⟨1, hR⟩ c
  refine ⟨T, ?_, LinearMap.opNorm_extendOfNorm_le K.denseRange_embed zero_le_one hR⟩
  intro i j
  have hsingle := T_apply (Finsupp.single i 1)
  simp only [K.embed_single, one_smul] at hsingle
  rw [hsingle]
  have hsingle' := R_apply (Finsupp.single i 1) (Finsupp.single j 1)
  simpa [L.embed_single, B_apply] using hsingle'

end Wormholes.PositiveKernel

namespace HilbertKernel.PositiveKernel

export Wormholes.PositiveKernel (hilbertNormedSpace exists_bilinear_extension)

end HilbertKernel.PositiveKernel

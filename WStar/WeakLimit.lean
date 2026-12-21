module

public import WStar.Predual
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Weak-star convergence of bounded families from matrix coefficients

Convergence on all matrix coefficients gives convergence on their linear span.
The uniform operator bound then extends this to the whole coefficient predual.
The result applies to arbitrary filters, including the finite-subset net used
for sums of orthogonal projections.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace WStar.OperatorPredual

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {I : Type*} {H K : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  (E : Submodule ℂ (Family H K))

local instance normedDualForLimits : NormedAddCommGroup (StrongDual ℂ E) := inferInstance

/-- The algebraic span of coefficients is dense in the predual. -/
theorem dense_coefficients :
    Dense {ψ : space E | ψ.val ∈ Submodule.span ℂ
      {f | ∃ i x y, f = coefficient E i x y}} := by
  intro ψ
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ ψ.property
  intro f hf
  exact ⟨⟨f, Submodule.le_topologicalClosure _ hf⟩, hf, rfl⟩

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  (e : A ≃ₗᵢ[ℂ] E) {α : Type*} {l : Filter α} {g : α → A} {g₀ : A} {M : ℝ}

/-- Eventual boundedness suffices to extend convergence from matrix coefficients
to every functional in the predual. -/
theorem tendsto_evaluate_of_coefficients_eventually (hM : 0 ≤ M) (hb : ∀ᶠ t in l, ‖g t‖ ≤ M)
    (h : ∀ i x y, Tendsto (fun t => inner ℂ y ((e (g t)).val i x)) l
      (𝓝 (inner ℂ y ((e g₀).val i x)))) :
    Tendsto (fun t => StrongDual.toWeakDual (evaluate E (e (g t)))) l
      (𝓝 (StrongDual.toWeakDual (evaluate E (e g₀)))) := by
  have hs : ∀ ψ ∈ Submodule.span ℂ {f | ∃ i x y, f = coefficient E i x y},
      Tendsto (fun t => ψ (e (g t))) l (𝓝 (ψ (e g₀))) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, x, y, rfl⟩ := hf
      exact h i x y
    | zero => exact tendsto_const_nhds
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ ha => exact ha.const_smul c
  have hbound : ∀ᶠ t in l, ‖evaluate E (e (g t))‖ ≤ M := by
    filter_upwards [hb] with t ht
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro ψ
    rw [evaluate_apply, mul_comm M]
    exact (ψ.val.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((e.norm_map (g t)).trans_le ht) (norm_nonneg _))
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  exact ContinuousLinearMap.tendsto_apply_of_dense (g := evaluate E (e g₀))
    (dense_coefficients E) hbound (fun ψ hψ => hs ψ.val hψ)

/-- A uniformly bounded family converging on every matrix coefficient converges
in the weak-star topology of the coefficient predual. -/
theorem tendsto_evaluate_of_coefficients (hM : 0 ≤ M) (hb : ∀ t, ‖g t‖ ≤ M)
    (h : ∀ i x y, Tendsto (fun t => inner ℂ y ((e (g t)).val i x)) l
      (𝓝 (inner ℂ y ((e g₀).val i x)))) :
    Tendsto (fun t => StrongDual.toWeakDual (evaluate E (e (g t)))) l
      (𝓝 (StrongDual.toWeakDual (evaluate E (e g₀)))) :=
  tendsto_evaluate_of_coefficients_eventually E e hM (Eventually.of_forall hb) h

end WStar.OperatorPredual

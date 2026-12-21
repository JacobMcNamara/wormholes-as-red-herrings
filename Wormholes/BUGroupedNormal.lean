module

public import Wormholes.BUNormal
public import WStar.Grouped

/-!
# Normality of diagonal actions after grouping Hilbert summands

A coefficient on a grouped sum pulls back to a series of original matrix
coefficients. The product of the coordinate norms is summable by Hölder's
inequality, so this series converges in the Banach predual. This proves
weak-star continuity without a bound on the net of arrows.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace OperatorPredual

export WStar.OperatorPredual (summable_grouped_coefficients grouped_coefficient_mem)

end OperatorPredual

open OperatorPredual

namespace TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds} {ι : Type*}
  (T : (X ⟶ Y) → (X' ⟶ Y')) (ρ : Obj → ι → Obj)
  (e : ∀ A, X'.ambient.overlapSpace A ≃ₗᵢ[ℂ] lp (fun i => X.ambient.overlapSpace (ρ A i)) 2)
  (d : ∀ A, Y'.ambient.overlapSpace A ≃ₗᵢ[ℂ] lp (fun i => Y.ambient.overlapSpace (ρ A i)) 2)
  (hT : ∀ f A x i, d A ((T f).val.val A x) i = f.val.val (ρ A i) (e A x i))

include hT in
theorem grouped_norm_le (f : X ⟶ Y) : ‖T f‖ ≤ ‖f‖ := by
  apply norm_le (T f) (norm_nonneg _)
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← (d A).norm_map, ← (e A).norm_map x]
  apply lp_norm_le_of_pointwise_bound _ _ (norm_nonneg _)
  intro i
  rw [hT]
  exact ((f.val.val (ρ A i)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_at_le f _) (norm_nonneg _))

/-- Bounded linearity is a consequence of the grouped coordinate action. -/
def groupedCLM : (X ⟶ Y) →L[ℂ] (X' ⟶ Y') :=
  ({ toFun := T
     map_add' f g := by
       apply hom_ext
       apply BUSum.arrow_ext
       intro A x
       apply (d A).injective
       change d A ((T (f + g)).val.val A x) = d A ((T f).val.val A x + (T g).val.val A x)
       rw [map_add]
       apply lp.ext
       funext i
       rw [lp.coeFn_add, Pi.add_apply, hT, hT, hT]
       rfl
     map_smul' c f := by
       apply hom_ext
       apply BUSum.arrow_ext
       intro A x
       apply (d A).injective
       change d A ((T (c • f)).val.val A x) = d A (c • (T f).val.val A x)
       rw [map_smul]
       apply lp.ext
       funext i
       rw [lp.coeFn_smul, Pi.smul_apply, hT, hT]
       rfl } : (X ⟶ Y) →ₗ[ℂ] (X' ⟶ Y')).mkContinuous 1
    (fun f => (grouped_norm_le T ρ e d hT f).trans_eq (one_mul _).symm)

variable {α : Type*}

include hT in
theorem normal_grouped [TopologicalSpace α] {g : α → (X ⟶ Y)}
    (hg : Continuous fun a => weak (g a)) :
    Continuous fun a => weak (T (g a)) := by
  let L : operatorSpace X Y →L[ℂ] operatorSpace X' Y' :=
    (matrixEquiv X' Y').toLinearIsometry.toContinuousLinearMap.comp
      ((groupedCLM T ρ e d hT).comp (matrixEquiv X Y).symm.toLinearIsometry.toContinuousLinearMap)
  have hL : ∀ A x y, (coefficient (operatorSpace X' Y') A x y).comp L ∈
      space (operatorSpace X Y) := by
    intro A x y
    apply grouped_coefficient_mem (operatorSpace X Y) (ρ A) (e A x) (d A y)
    intro v
    obtain ⟨f, rfl⟩ := (matrixEquiv X Y).surjective v
    change inner ℂ y ((T ((matrixEquiv X Y).symm (matrixEquiv X Y f))).val.val A x) =
      ∑' i, inner ℂ (d A y i) (f.val.val (ρ A i) (e A x i))
    rw [LinearIsometryEquiv.symm_apply_apply, ← (d A).inner_map_map, lp.inner_eq_tsum]
    exact tsum_congr (fun i => congrArg (inner ℂ (d A y i)) (hT f A x i))
  have hc := continuous_evaluate_map (operatorSpace X Y) (operatorSpace X' Y') L hL
    (f := fun a => matrixEquiv X Y (g a)) hg
  have hcomp (a : α) : L (matrixEquiv X Y (g a)) = matrixEquiv X' Y' (T (g a)) := by
    change matrixEquiv X' Y' (T ((matrixEquiv X Y).symm (matrixEquiv X Y (g a)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  simp only [hcomp] at hc
  exact hc

include hT in
theorem continuous_weak_grouped :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (T (fromWeak φ))) :=
  normal_grouped T ρ e d hT (g := fun φ => fromWeak φ)
    (by simp only [weak_fromWeak]; exact continuous_id)

include hT in
theorem tendsto_weak_grouped {ℓ : Filter α} {g : α → (X ⟶ Y)} {f : X ⟶ Y}
    (hg : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f))) :
    Tendsto (fun a => weak (T (g a))) ℓ (𝓝 (weak (T f))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_weak_grouped T ρ e d hT).continuousAt.tendsto.comp hg

end TracePairingData.CBU
end Wormholes

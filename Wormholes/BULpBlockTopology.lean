module

public import Wormholes.LpOperator
public import Wormholes.StrongContinuity

/-!
# Weak operator convergence on Hilbert direct sums

For a uniformly bounded net of coordinatewise operators, the weak
operator topology is detected on the individual summands. Fixing the
output test vector reduces the converse to convergence of bounded
linear functionals on the dense subspace of finite input sums.
-/

@[expose] public noncomputable section

open Filter
open scoped Classical Topology

namespace Wormholes

variable {ι α : Type*} {ℓ : Filter α} {E targetSpaces : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]
  (T : α → ∀ i, E i →L[ℂ] targetSpaces i) (U : ∀ i, E i →L[ℂ] targetSpaces i)
  (hT : ∀ a, ∃ M : ℝ, ∀ i, ‖T a i‖ ≤ M) (hU : ∃ M : ℝ, ∀ i, ‖U i‖ ≤ M)

/-- Restriction to a single summand needs no uniform bound over the net. -/
theorem tendsto_coeff_of_lpMap
    (h : ∀ (x : lp E 2) (y : lp targetSpaces 2),
      Tendsto (fun a => inner ℂ y (lpMap (T a) (hT a) x)) ℓ
        (𝓝 (inner ℂ y (lpMap U hU x))))
    (i : ι) (x : E i) (y : targetSpaces i) :
    Tendsto (fun a => inner ℂ y (T a i x)) ℓ (𝓝 (inner ℂ y (U i x))) := by
  simpa only [lpMap_single, lp.inner_single_left, lp.single_apply_self] using
    h (lp.single 2 i x) (lp.single 2 i y)

/-- An eventual common bound suffices to extend convergence to the entire sum. -/
theorem tendsto_lpMap_of_coeff {M : ℝ} (hb : ∀ᶠ a in ℓ, ∀ i, ‖T a i‖ ≤ M)
    (h : ∀ (i : ι) (x : E i) (y : targetSpaces i),
      Tendsto (fun a => inner ℂ y (T a i x)) ℓ (𝓝 (inner ℂ y (U i x))))
    (x : lp E 2) (y : lp targetSpaces 2) :
    Tendsto (fun a => inner ℂ y (lpMap (T a) (hT a) x)) ℓ
      (𝓝 (inner ℂ y (lpMap U hU x))) := by
  let L := fun a => (innerSL ℂ y).comp (lpMap (T a) (hT a))
  let L₀ := (innerSL ℂ y).comp (lpMap U hU)
  let D : Set (lp E 2) := {z | ∃ s : Finset ι, ∃ v : ∀ i, E i,
    z = ∑ i ∈ s, lp.single 2 i (v i)}
  have hd : Dense D := by
    intro z
    apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top z)
    exact Eventually.of_forall fun s => ⟨s, fun i => z i, rfl⟩
  have hc : ∀ z ∈ D, Tendsto (fun a => L a z) ℓ (𝓝 (L₀ z)) := by
    rintro z ⟨s, v, rfl⟩
    simp only [map_sum]
    apply tendsto_finsetSum s
    intro i _
    simpa only [L, L₀, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      lpMap_single, lp.inner_single_right] using h i (v i) (y i)
  have hbound : ∀ᶠ a in ℓ, ‖L a‖ ≤ ‖innerSL ℂ y‖ * max M 0 := by
    filter_upwards [hb] with a ha
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left
        (lpMap_norm_le (T a) (hT a) (le_max_right M 0)
          (fun i => (ha i).trans (le_max_left M 0))) (norm_nonneg _))
  exact tendsto_strong_of_dense_bound L L₀ hd hc
    (mul_nonneg (norm_nonneg _) (le_max_right M 0)) hbound x

/-- Weak operator convergence of a bounded net of direct sums is equivalent
to convergence of every coordinate matrix coefficient. -/
theorem tendsto_lpMap_iff_coeff {M : ℝ} (hb : ∀ a i, ‖T a i‖ ≤ M) :
    (∀ (x : lp E 2) (y : lp targetSpaces 2),
      Tendsto (fun a => inner ℂ y (lpMap (T a) (hT a) x)) ℓ
        (𝓝 (inner ℂ y (lpMap U hU x)))) ↔
    ∀ (i : ι) (x : E i) (y : targetSpaces i),
      Tendsto (fun a => inner ℂ y (T a i x)) ℓ (𝓝 (inner ℂ y (U i x))) :=
  ⟨tendsto_coeff_of_lpMap T U hT hU,
    tendsto_lpMap_of_coeff T U hT hU (Eventually.of_forall hb)⟩

end Wormholes

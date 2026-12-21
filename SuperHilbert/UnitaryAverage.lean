module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging a rank-one operator over a compact group

Strong continuity suffices for the translates of each fixed rank-one
operator to depend continuously on the group element in operator norm.
Their Bochner integral against a finite left-invariant measure is a
bounded intertwiner. No separability hypotheses are needed.
-/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace

namespace SuperHilbert

variable {G E F : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (σ : G →* (F ≃ₗᵢ[ℂ] F))
  (hρ : ∀ x, Continuous (fun g => ρ g x)) (hσ : ∀ y, Continuous (fun g => σ g y))

include hρ hσ in
theorem continuous_rankOne_orbit (x : E) (y : F) :
    Continuous (fun g => rankOne ℂ (σ g y) (ρ g x)) := by
  have h : Continuous (fun g => innerSL ℂ (ρ g x)) :=
    (innerSL ℂ (E := E)).continuous.comp (hρ x)
  exact ((ContinuousLinearMap.smulRightL ℂ E F).continuous.comp h).clm_apply (hσ y)

variable [MeasurableSpace G] (μ : Measure G)

/-- Average of the operator carrying the source vector into the target
line, with bra from the first vector and ket from the second. -/
def rankOneAverage (x : E) (y : F) : E →L[ℂ] F :=
  ∫ g, rankOne ℂ (σ g y) (ρ g x) ∂μ

variable [CompactSpace G] [BorelSpace G] [IsFiniteMeasure μ]

include hρ hσ

theorem rankOneAverage_apply (x : E) (y : F) (z : E) :
    rankOneAverage ρ σ μ x y z = ∫ g, inner ℂ (ρ g x) z • σ g y ∂μ :=
  ContinuousLinearMap.integral_apply
    ((continuous_rankOne_orbit ρ σ hρ hσ x y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) z

variable [CompleteSpace F]

theorem rankOneAverage_inner (x : E) (y : F) (z : E) (t : F) :
    inner ℂ t (rankOneAverage ρ σ μ x y z) =
      ∫ g, star (inner ℂ z (ρ g x)) * inner ℂ t (σ g y) ∂μ := by
  have hc : Continuous (fun g => inner ℂ (ρ g x) z • σ g y) :=
    ((hρ x).inner continuous_const).smul (hσ y)
  rw [rankOneAverage_apply ρ σ hρ hσ, ← innerSL_apply_apply,
    ← ContinuousLinearMap.integral_comp_comm _
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with g
  rw [innerSL_apply_apply, inner_smul_right]
  exact congrArg (· * inner ℂ t (σ g y)) (inner_conj_symm (𝕜 := ℂ) (ρ g x) z).symm

theorem rankOneAverage_intertwines [IsTopologicalGroup G] [μ.IsMulLeftInvariant]
    (x : E) (y : F) (k : G) (z : E) :
    rankOneAverage ρ σ μ x y (ρ k z) = σ k (rankOneAverage ρ σ μ x y z) := by
  rw [rankOneAverage_apply ρ σ hρ hσ, rankOneAverage_apply ρ σ hρ hσ,
    ← integral_mul_left_eq_self (fun g => inner ℂ (ρ g x) (ρ k z) • σ g y) k]
  refine Eq.trans ?_ ((σ k).toLinearIsometry.integral_comp_comm
    (fun g => inner ℂ (ρ g x) z • σ g y))
  apply integral_congr_ae
  filter_upwards with g
  rw [map_mul, map_mul]
  change inner ℂ (ρ k (ρ g x)) (ρ k z) • σ k (σ g y) =
    σ k (inner ℂ (ρ g x) z • σ g y)
  rw [LinearIsometryEquiv.inner_map_map, map_smul]

end SuperHilbert

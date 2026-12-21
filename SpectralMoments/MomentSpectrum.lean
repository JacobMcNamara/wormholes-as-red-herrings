module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# A spectral obstruction from positive doubling moments

A positive first moment and the doubling inequalities force the Gelfand
radius to be at least the first moment. For a product of two commuting
shifted operators, this rules out a singleton spectrum for either factor
at its shift. No Hilbert-space or self-adjointness assumption is needed.
-/

public section

open Filter
open scoped Topology

namespace SpectralMoments

/-- Doubling inequalities give a lower bound on the Gelfand radius through
the subsequence of powers indexed by powers of two. -/
theorem le_gelfandRadius_of_doubling_moments {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : E →L[ℂ] E) (φ : (E →L[ℂ] E) →L[ℂ] ℂ)
    (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖) (hpos : 0 < (φ q).re)
    (hd : ∀ n : ℕ, ((φ (q ^ n)).re) ^ 2 ≤ (φ (q ^ (2 * n))).re) :
    (φ q).re ≤ gelfandRadius q := by
  let m := (φ q).re
  have hm : 0 < m := hpos
  have hlower (k : ℕ) : m ^ (2 ^ k) ≤ (φ (q ^ (2 ^ k))).re := by
    induction k with
    | zero => simp only [pow_zero, pow_one]; exact le_rfl
    | succ k ih =>
      have hsq := pow_le_pow_left₀ (pow_nonneg hm.le (2 ^ k)) ih 2
      calc
        m ^ (2 ^ (k + 1)) = (m ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ ((φ (q ^ (2 ^ k))).re) ^ 2 := hsq
        _ ≤ (φ (q ^ (2 * (2 ^ k)))).re := hd (2 ^ k)
        _ = (φ (q ^ (2 ^ (k + 1)))).re := by rw [pow_succ, Nat.mul_comm 2]
  have hroot (k : ℕ) : m ≤ ‖q ^ (2 ^ k)‖ ^ (((2 ^ k : ℕ) : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos hm.le (norm_nonneg _) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact (hlower k).trans ((Complex.re_le_norm _).trans (hφ _))
  apply ge_of_tendsto ((tendsto_gelfandRadius q).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by norm_num)))
  exact Eventually.of_forall hroot

/-- Positive doubling moments of the shifted commuting product prevent
`A` from having only the proposed scalar in its spectrum. The real shift
may have either sign or vanish. -/
theorem spectrum_ne_singleton_of_moments {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (r : ℝ) (hcomm : Commute A B)
    (φ : (E →L[ℂ] E) →L[ℂ] ℂ) (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖)
    (hpos : 0 < (φ ((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1))).re)
    (hd : ∀ n : ℕ,
      ((φ (((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1)) ^ n)).re) ^ 2 ≤
        (φ (((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1)) ^ (2 * n))).re) :
    spectrum ℂ A ≠ {(r : ℂ)} := by
  intro hspec
  let C := A - (r : ℂ) • (1 : E →L[ℂ] E)
  let D := B - (r : ℂ) • (1 : E →L[ℂ] E)
  have hCspec : spectrum ℂ C = {0} := by
    change spectrum ℂ (A - (r : ℂ) • (1 : E →L[ℂ] E)) = {0}
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq, hspec]
    simp
  have hCrad : spectralRadius ℂ C = 0 :=
    TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero.mpr hCspec.subset
  have hCzero : gelfandRadius C = 0 := by
    apply le_antisymm _ (gelfandRadius_nonneg C)
    apply ENNReal.ofReal_eq_zero.mp
    rw [← spectrum.spectralRadius_eq_gelfandRadius, hCrad]
  have hDC : Commute D C :=
    (hcomm.symm.sub_right ((Commute.one_right B).smul_right (r : ℂ))).sub_left
      ((Commute.one_left C).smul_left (r : ℂ))
  have hprod : gelfandRadius (D * C) ≤ 0 := by
    simpa only [hCzero, mul_zero] using hDC.gelfandRadius_mul_le
  have hlower := le_gelfandRadius_of_doubling_moments (D * C) φ hφ hpos hd
  exact (not_le_of_gt hpos) (hlower.trans hprod)

end SpectralMoments

module

public import SpectralMoments.MomentSpectrum

/-! Compatibility with the original positive-shift statement. -/

public section

namespace Wormholes

export SpectralMoments (le_gelfandRadius_of_doubling_moments)

/-- The spectral obstruction specialized to a positive shift. -/
theorem spectrum_ne_singleton_of_moments {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (r : ℝ) (_hr : 0 < r) (hcomm : Commute A B)
    (φ : (E →L[ℂ] E) →L[ℂ] ℂ) (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖)
    (hpos : 0 < (φ ((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1))).re)
    (hd : ∀ n : ℕ,
      ((φ (((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1)) ^ n)).re) ^ 2 ≤
        (φ (((B - (r : ℂ) • 1) * (A - (r : ℂ) • 1)) ^ (2 * n))).re) :
    spectrum ℂ A ≠ {(r : ℂ)} :=
  SpectralMoments.spectrum_ne_singleton_of_moments A B r hcomm φ hφ hpos hd

end Wormholes

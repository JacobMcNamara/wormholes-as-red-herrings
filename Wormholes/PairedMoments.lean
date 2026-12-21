module

public import Wormholes.MomentSpectrum
public import SpectralMoments.PairedMoments

/-! Compatibility with the original paired span and positive-shift statement. -/

public section

namespace Wormholes

export SpectralMoments (pairSpan)

namespace pairSpan

export SpectralMoments.pairSpan (eq_1 generator mul_mem moment_sum moment_nonneg variance)

end pairSpan

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A positive real shift is nonzero, as required by the paired moment argument. -/
theorem spectrum_ne_singleton_of_pairs
    (p : ι → (E →L[ℂ] E) × (E →L[ℂ] E))
    (hu : 1 ∈ pairSpan p) (hm : ∀ i j, p i * p j ∈ pairSpan p)
    (φ : (E →L[ℂ] E) →L[ℂ] ℂ) (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖) (hf : φ 1 = 1)
    (hs : ∀ i j, (φ ((p i).2 * (p j).1)).re = (φ ((p j).2 * (p i).1)).re)
    (hp : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (φ ((p i).2 * (p j).1)).re)
    (i : ι) (hrev : ((p i).2, (p i).1) ∈ pairSpan p)
    (hcomm : Commute (p i).1 (p i).2) (hi : φ (p i).1 = 0)
    (r : ℝ) (hr : 0 < r) : spectrum ℂ (p i).1 ≠ {(r : ℂ)} :=
  SpectralMoments.spectrum_ne_singleton_of_pairs p hu hm φ hφ hf hs hp i hrev hcomm hi r hr.ne'

end Wormholes

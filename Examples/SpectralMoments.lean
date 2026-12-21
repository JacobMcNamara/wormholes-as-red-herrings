module

import SpectralMoments

/-! # Applications of spectral and paired moment bounds -/

open SpectralMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (φ : (E →L[ℂ] E) →L[ℂ] ℂ) (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖) (hu : φ 1 = 1)

include hφ hu

-- The normalized first moment of the identity bounds its Gelfand radius.
example : 1 ≤ gelfandRadius (1 : E →L[ℂ] E) := by
  simpa [hu] using le_gelfandRadius_of_doubling_moments 1 φ hφ
    (by simp [hu]) (by intro n; simp [hu])

-- If A shifted by +1 is an involution, its spectrum cannot be just {-1}.
example [CompleteSpace E] (A : E →L[ℂ] E) (h : (A + 1) ^ 2 = 1) :
    spectrum ℂ A ≠ {-1} := by
  rw [sq] at h
  simpa using spectrum_ne_singleton_of_moments A A (-1) (Commute.refl A) φ hφ
    (by simp [h, hu]) (by intro n; simp [h, hu])

omit hφ hu in
-- A vector paired with zero has zero expectation. This part is purely algebraic.
example {ι T : Type*} [Ring T] [Algebra ℝ T] (p : ι → T × T) (f : T →ₗ[ℝ] ℝ)
    (hunit : 1 ∈ pairSpan p) (hf : f 1 = 1)
    (hs : ∀ i j, f ((p i).2 * (p j).1) = f ((p j).2 * (p i).1))
    (hp : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * f ((p i).2 * (p j).1))
    (x : T) (hx : (x, 0) ∈ pairSpan p) : f x = 0 := by
  have h := pairSpan.variance p f hunit hf hs hp hx
  rw [zero_mul, map_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

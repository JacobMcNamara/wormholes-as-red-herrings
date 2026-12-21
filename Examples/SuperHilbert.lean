module

import SuperHilbert

/-! # Approximation by even vectors and exchange of parity sectors -/

open SuperHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (grading : Grading E)

-- The odd part contributes a fixed amount to the error of any even approximation.
example (x y : E) (hy : grading.Homogeneous false y) :
    ‖x - y‖ ^ 2 = ‖grading.component false x - y‖ ^ 2 + ‖grading.component true x‖ ^ 2 := by
  simpa only [map_sub, grading.component_of_homogeneous hy, Bool.true_eq_false,
    ↓reduceIte, sub_zero] using grading.norm_sq_components (x - y)

-- In finite dimension, trace zero gives a unitary interchanging even and odd vectors.
example [FiniteDimensional ℂ E] (ht : LinearMap.trace ℂ E grading.parity.toLinearEquiv.toLinearMap = 0) :
    ∃ T : E ≃ₗᵢ[ℂ] E, ∀ x, grading.parity (T x) = -T (grading.parity x) := by
  let V := grading.parity.trans (LinearIsometryEquiv.neg ℂ)
  have hv : Function.Involutive V := by
    intro x
    change -grading.parity (-grading.parity x) = x
    rw [map_neg, grading.involutive, neg_neg]
  have htrace : LinearMap.trace ℂ E grading.parity.toLinearEquiv.toLinearMap =
      LinearMap.trace ℂ E V.toLinearEquiv.toLinearMap := by
    change _ = LinearMap.trace ℂ E (-grading.parity.toLinearEquiv.toLinearMap)
    rw [map_neg, ht, neg_zero]
  obtain ⟨T, hT⟩ := unitary_involution_conjugacy grading.parity V grading.involutive hv rfl htrace
  exact ⟨T, fun x => neg_eq_iff_eq_neg.mp (hT x)⟩

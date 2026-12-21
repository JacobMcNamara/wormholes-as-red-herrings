module

public import Wormholes.FermionParityPhasePairing

/-! # Super Hermitian pairings on homogeneous tensor products -/

@[expose] public noncomputable section

namespace Wormholes.FermionParityPhase

theorem koszul_comm (p q : Bool) : koszul p q = koszul q p := by
  cases p <;> cases q <;> rfl

variable {H K V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The phase defect yields the tensor pairing formula when the right factors are homogeneous. -/
theorem superPairing_tensor_right (grading₁ : Grading H) (grading₂ : Grading K) (grading₃ : Grading V)
    (pure : H →L[ℂ] K →L[ℂ] V)
    (he : ∀ x y, grading₃.parity (pure x y) = pure (grading₁.parity x) (grading₂.parity y))
    (hi : ∀ x y x' y', inner ℂ (pure x y) (pure x' y') = inner ℂ x x' * inner ℂ y y')
    (x : H) (y : K) {p q : Bool} {x' : H} {y' : K}
    (hx' : grading₁.Homogeneous p x') (hy' : grading₂.Homogeneous q y') :
    superPairing grading₃ (pure x y) (pure x' y') =
      koszul p q * (superPairing grading₁ x x' * superPairing grading₂ y y') := by
  rw [superPairing,phase_tensor_homogeneous grading₁ grading₂ grading₃ pure he hx' hy',inner_smul_right,hi]
  rfl

/-- The usual super tensor-product rule: the sign crosses the left second factor
past the right first factor. Orthogonality handles unmatched homogeneous degrees. -/
theorem superPairing_tensor (grading₁ : Grading H) (grading₂ : Grading K) (grading₃ : Grading V)
    (pure : H →L[ℂ] K →L[ℂ] V)
    (he : ∀ x y, grading₃.parity (pure x y) = pure (grading₁.parity x) (grading₂.parity y))
    (hi : ∀ x y x' y', inner ℂ (pure x y) (pure x' y') = inner ℂ x x' * inner ℂ y y')
    (x : H) {p q r : Bool} {y : K} {x' : H} {y' : K}
    (hy : grading₂.Homogeneous q y) (hx' : grading₁.Homogeneous p x') (hy' : grading₂.Homogeneous r y') :
    superPairing grading₃ (pure x y) (pure x' y') =
      koszul q p * (superPairing grading₁ x x' * superPairing grading₂ y y') := by
  rw [superPairing_tensor_right grading₁ grading₂ grading₃ pure he hi x y hx' hy']
  by_cases hqr : q = r
  · subst r
    rw [koszul_comm p q]
  · rw [superPairing_orthogonal grading₂ hy hy' hqr,mul_zero,mul_zero,mul_zero]

end Wormholes.FermionParityPhase

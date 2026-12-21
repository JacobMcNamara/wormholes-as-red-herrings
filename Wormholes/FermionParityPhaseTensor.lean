module

public import Wormholes.FermionParityPhaseAntiunitary

/-! # The Koszul defect of the target phase on homogeneous tensors -/

@[expose] public noncomputable section

namespace Wormholes.FermionParityPhase

/-- The super interchange sign on a pair of homogeneous degrees. -/
def koszul (p q : Bool) : ℂ := if p && q then -1 else 1

theorem coefficient_ne_zero (p : Bool) : coefficient p ≠ 0 := by
  cases p <;> simp [coefficient]

theorem coefficient_tensor (p q : Bool) :
    coefficient (p ^^ q) = koszul p q * (coefficient p * coefficient q) := by
  cases p <;> cases q <;> norm_num [coefficient,koszul]

/-- The ratio between the tensor-product phase and the separate phases is the Koszul sign. -/
theorem coefficient_tensor_ratio (p q : Bool) :
    coefficient (p ^^ q) / (coefficient p * coefficient q) = koszul p q :=
  (div_eq_iff (mul_ne_zero (coefficient_ne_zero p) (coefficient_ne_zero q))).mpr
    (coefficient_tensor p q)

variable {H K V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem homogeneous_tensor (grading₁ : Grading H) (grading₂ : Grading K) (grading₃ : Grading V)
    (pure : H →L[ℂ] K →L[ℂ] V)
    (he : ∀ x y, grading₃.parity (pure x y) = pure (grading₁.parity x) (grading₂.parity y))
    {p q : Bool} {x : H} {y : K} (hx : grading₁.Homogeneous p x) (hy : grading₂.Homogeneous q y) :
    grading₃.Homogeneous (p ^^ q) (pure x y) := by
  cases p <;> cases q <;> simp only [Grading.Homogeneous] at hx hy ⊢ <;>
    simpa [hx,hy] using he x y

/-- The coefficient identity acts on any even continuous tensor preparation map. -/
theorem phase_tensor_homogeneous (grading₁ : Grading H) (grading₂ : Grading K) (grading₃ : Grading V)
    (pure : H →L[ℂ] K →L[ℂ] V)
    (he : ∀ x y, grading₃.parity (pure x y) = pure (grading₁.parity x) (grading₂.parity y))
    {p q : Bool} {x : H} {y : K} (hx : grading₁.Homogeneous p x) (hy : grading₂.Homogeneous q y) :
    phase grading₃ (pure x y) = koszul p q • pure (phase grading₁ x) (phase grading₂ y) := by
  rw [phase_homogeneous grading₃ (homogeneous_tensor grading₁ grading₂ grading₃ pure he hx hy),
    phase_homogeneous grading₁ hx,phase_homogeneous grading₂ hy]
  simp only [map_smul,smul_apply,smul_smul,coefficient_tensor]
  rw [mul_comm (coefficient q) (coefficient p)]

end Wormholes.FermionParityPhase

module

public import Wormholes.FermionParityPhase

/-!
# Multiplication of the antiunitary by i^F

An even antiunitary conjugates `i^F` to `(i^F)⁻¹`. The two phases therefore
cancel in its square, whether the square is 1 or fermion parity.
-/

@[expose] public noncomputable section

namespace Wormholes.FermionParityPhase

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem component_natural (grading₁ : Grading H) (grading₂ : Grading K) (T : H →L[ℂ] K)
    (hT : ∀ x, T (grading₁.parity x) = grading₂.parity (T x)) (p : Bool) (x : H) :
    T (grading₁.component p x) = grading₂.component p (T x) := by
  cases p <;> simp only [Grading.component_false_apply,Grading.component_true_apply,
    map_smul,map_add,map_sub,hT]

/-- The target phase is natural for every even bounded complex-linear map. -/
theorem phase_natural (grading₁ : Grading H) (grading₂ : Grading K) (T : H →L[ℂ] K)
    (hT : ∀ x, T (grading₁.parity x) = grading₂.parity (T x)) (x : H) :
    T (phase grading₁ x) = phase grading₂ (T x) := by
  simp only [phase_apply,phaseMap_apply,map_add,map_smul,component_natural grading₁ grading₂ T hT]

theorem antiunitary_component (grading₁ : Grading H) (grading₂ : Grading K) (J : H ≃ₗᵢ⋆[ℂ] K)
    (hJ : ∀ x, J (grading₁.parity x) = grading₂.parity (J x)) (p : Bool) (x : H) :
    J (grading₁.component p x) = grading₂.component p (J x) := by
  cases p <;> simp [Grading.component_false_apply,Grading.component_true_apply,
    map_smulₛₗ,starRingEnd_apply,hJ]

/-- Even antiunitaries reverse the target phase. -/
theorem antiunitary_phase (grading₁ : Grading H) (grading₂ : Grading K) (J : H ≃ₗᵢ⋆[ℂ] K)
    (hJ : ∀ x, J (grading₁.parity x) = grading₂.parity (J x)) (x : H) :
    J (phase grading₁ x) = (phase grading₂).symm (J x) := by
  change J (phaseMap grading₁ x) = inverseMap grading₂ (J x)
  rw [phaseMap_apply,inverseMap_apply,map_add,map_smulₛₗ,
    antiunitary_component grading₁ grading₂ J hJ,antiunitary_component grading₁ grading₂ J hJ]
  rw [show (starRingEnd ℂ) Complex.I = -Complex.I from Complex.conj_I]

theorem antiunitary_conjugate (grading₁ : Grading H) (grading₂ : Grading K) (J : H ≃ₗᵢ⋆[ℂ] K)
    (hJ : ∀ x, J (grading₁.parity x) = grading₂.parity (J x)) (y : K) :
    J (phase grading₁ (J.symm y)) = (phase grading₂).symm y := by
  rw [antiunitary_phase grading₁ grading₂ J hJ,LinearIsometryEquiv.apply_symm_apply]

/-- Postcompose an antiunitary with the phase on its target space. -/
def withParityPhase (grading₂ : Grading K) (J : H ≃ₗᵢ⋆[ℂ] K) : H ≃ₗᵢ⋆[ℂ] K :=
  J.trans (phase grading₂)

@[simp] theorem withParityPhase_apply (grading₂ : Grading K) (J : H ≃ₗᵢ⋆[ℂ] K) (x : H) :
    withParityPhase grading₂ J x = phase grading₂ (J x) := rfl

/-- Two target phases cancel across an even antiunitary. -/
theorem withParityPhase_comp (grading₁ : Grading H) (grading₂ : Grading K)
    (J : H ≃ₗᵢ⋆[ℂ] K) (L : K ≃ₗᵢ⋆[ℂ] H)
    (hL : ∀ y, L (grading₂.parity y) = grading₁.parity (L y)) (x : H) :
    withParityPhase grading₁ L (withParityPhase grading₂ J x) = L (J x) := by
  rw [withParityPhase_apply,withParityPhase_apply,antiunitary_phase grading₂ grading₁ L hL,
    LinearIsometryEquiv.apply_symm_apply]

/-- Multiplication by `i^F` leaves the square of an even antiunitary unchanged. -/
theorem withParityPhase_square (grading₁ : Grading H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (grading₁.parity x) = grading₁.parity (J x)) (x : H) :
    withParityPhase grading₁ J (withParityPhase grading₁ J x) = J (J x) :=
  withParityPhase_comp grading₁ grading₁ J J hJ x

theorem withParityPhase_involutive_iff (grading₁ : Grading H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (grading₁.parity x) = grading₁.parity (J x)) :
    Function.Involutive (withParityPhase grading₁ J) ↔ Function.Involutive J := by
  simp only [Function.Involutive,withParityPhase_square grading₁ J hJ]

theorem withParityPhase_square_parity_iff (grading₁ : Grading H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (grading₁.parity x) = grading₁.parity (J x)) :
    (∀ x, withParityPhase grading₁ J (withParityPhase grading₁ J x) = grading₁.parity x) ↔
      ∀ x, J (J x) = grading₁.parity x := by
  simp only [withParityPhase_square grading₁ J hJ]

/-- Even natural transformations continue to intertwine after target-phase correction. -/
theorem withParityPhase_natural (grading₁ : Grading H) (grading₂ : Grading K)
    (J : H ≃ₗᵢ⋆[ℂ] H) (L : K ≃ₗᵢ⋆[ℂ] K) (T : H →L[ℂ] K)
    (hT : ∀ x, T (grading₁.parity x) = grading₂.parity (T x))
    (hJL : ∀ x, T (J x) = L (T x)) (x : H) :
    T (withParityPhase grading₁ J x) = withParityPhase grading₂ L (T x) := by
  rw [withParityPhase_apply,withParityPhase_apply,phase_natural grading₁ grading₂ T hT,hJL]

end Wormholes.FermionParityPhase

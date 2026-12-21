module

public import Wormholes.FermionParityPhaseTensor

/-! # The super Hermitian pairing from the target phase

Lean's complex inner product is conjugate-linear in its first slot and linear
in its second slot. Accordingly the phase is placed in the second slot:
`superPairing grading₁ x y = inner ℂ x (phase grading₁ y)`. An odd diagonal is therefore
`+i` times the ordinary squared norm. Applying the phase in the first slot
recovers the positive ordinary Hilbert inner product.
-/

@[expose] public noncomputable section

namespace Wormholes.FermionParityPhase

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Conjugate-linear in `x`, linear in `y`, with the phase on the second slot. -/
def superPairing (grading₁ : Grading H) (x y : H) : ℂ := inner ℂ x (phase grading₁ y)

@[simp] theorem superPairing_add_left (grading₁ : Grading H) (x y z : H) :
    superPairing grading₁ (x+y) z = superPairing grading₁ x z + superPairing grading₁ y z :=
  inner_add_left _ _ _

@[simp] theorem superPairing_add_right (grading₁ : Grading H) (x y z : H) :
    superPairing grading₁ x (y+z) = superPairing grading₁ x y + superPairing grading₁ x z := by
  simp only [superPairing,map_add,inner_add_right]

@[simp] theorem superPairing_smul_left (grading₁ : Grading H) (c : ℂ) (x y : H) :
    superPairing grading₁ (c • x) y = star c * superPairing grading₁ x y :=
  inner_smul_left _ _ _

@[simp] theorem superPairing_smul_right (grading₁ : Grading H) (c : ℂ) (x y : H) :
    superPairing grading₁ x (c • y) = c * superPairing grading₁ x y := by
  simp only [superPairing,map_smul,inner_smul_right]

theorem superPairing_homogeneous (grading₁ : Grading H) (x : H) {p : Bool} {y : H}
    (hy : grading₁.Homogeneous p y) : superPairing grading₁ x y = coefficient p * inner ℂ x y := by
  rw [superPairing,phase_homogeneous grading₁ hy,inner_smul_right]

theorem superPairing_self (grading₁ : Grading H) {p : Bool} {x : H}
    (hx : grading₁.Homogeneous p x) :
    superPairing grading₁ x x = coefficient p * (‖x‖ : ℂ) ^ 2 := by
  rw [superPairing_homogeneous grading₁ x hx,inner_self_eq_norm_sq_to_K]
  rfl

theorem superPairing_even_diagonal (grading₁ : Grading H) {x : H}
    (hx : grading₁.Homogeneous false x) : superPairing grading₁ x x = (‖x‖ : ℂ) ^ 2 := by
  simpa only [coefficient,Bool.false_eq_true,ite_false,one_mul] using superPairing_self grading₁ hx

theorem superPairing_odd_diagonal (grading₁ : Grading H) {x : H}
    (hx : grading₁.Homogeneous true x) : superPairing grading₁ x x = Complex.I * (‖x‖ : ℂ) ^ 2 :=
  superPairing_self grading₁ hx

theorem superPairing_orthogonal (grading₁ : Grading H) {p q : Bool} {x y : H}
    (hx : grading₁.Homogeneous p x) (hy : grading₁.Homogeneous q y) (hpq : p ≠ q) :
    superPairing grading₁ x y = 0 := by
  rw [superPairing_homogeneous grading₁ x hy,grading₁.inner_eq_zero_of_ne hx hy hpq,mul_zero]

/-- The pairing is Hermitian on the even sector and anti-Hermitian on the odd sector. -/
theorem superPairing_graded_symmetry (grading₁ : Grading H) {p q : Bool} {x y : H}
    (hx : grading₁.Homogeneous p x) (hy : grading₁.Homogeneous q y) :
    superPairing grading₁ x y = koszul p q * star (superPairing grading₁ y x) := by
  by_cases he : p = q
  · subst q
    rw [superPairing_homogeneous grading₁ x hy,superPairing_homogeneous grading₁ y hx]
    cases p <;> simp [coefficient,koszul,mul_comm]
  · rw [superPairing_orthogonal grading₁ hx hy he,superPairing_orthogonal grading₁ hy hx (Ne.symm he)]
    simp

/-- The first slot is conjugate-linear, so inserting `i^F` there cancels the second-slot phase. -/
theorem superPairing_recover (grading₁ : Grading H) (x y : H) :
    superPairing grading₁ (phase grading₁ x) y = inner ℂ x y :=
  (phase grading₁).inner_map_map x y

theorem superPairing_eq_inverse_left (grading₁ : Grading H) (x y : H) :
    superPairing grading₁ x y = inner ℂ ((phase grading₁).symm x) y := by
  have he := (phase grading₁).inner_map_map ((phase grading₁).symm x) y
  simpa only [superPairing,LinearIsometryEquiv.apply_symm_apply] using he

theorem superPairing_left_nondegenerate (grading₁ : Grading H) (x : H)
    (hx : ∀ y, superPairing grading₁ x y = 0) : x = 0 := by
  have he := hx ((phase grading₁).symm x)
  change inner ℂ x (phase grading₁ ((phase grading₁).symm x)) = 0 at he
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact inner_self_eq_zero.mp he

theorem superPairing_right_nondegenerate (grading₁ : Grading H) (y : H)
    (hy : ∀ x, superPairing grading₁ x y = 0) : y = 0 := by
  have he := hy (phase grading₁ y)
  rw [superPairing_recover] at he
  exact inner_self_eq_zero.mp he

theorem inverse_natural (grading₁ : Grading H) (grading₂ : Grading K) (T : H →L[ℂ] K)
    (hT : ∀ x, T (grading₁.parity x) = grading₂.parity (T x)) (x : H) :
    T ((phase grading₁).symm x) = (phase grading₂).symm (T x) := by
  apply (phase grading₂).injective
  rw [← phase_natural grading₁ grading₂ T hT,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The ordinary Hilbert adjoint is also the adjoint for the super pairing on even maps. -/
theorem superPairing_adjoint [CompleteSpace H] [CompleteSpace K]
    (grading₁ : Grading H) (grading₂ : Grading K) (T : H →L[ℂ] K)
    (hT : ∀ x, T (grading₁.parity x) = grading₂.parity (T x)) (x : H) (y : K) :
    superPairing grading₂ (T x) y = superPairing grading₁ x (T.adjoint y) := by
  rw [superPairing_eq_inverse_left,superPairing_eq_inverse_left,
    ← inverse_natural grading₁ grading₂ T hT,ContinuousLinearMap.adjoint_inner_right]

end Wormholes.FermionParityPhase

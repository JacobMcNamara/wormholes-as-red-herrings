module

public import Wormholes.Grading

/-! # The target-space phase `i^F`

The phase is the identity on the even part and multiplication by `i` on the odd
part of an arbitrary complex inner-product space. It is a unitary square root
of parity. This construction concerns the target grading, independently of any
choice of geometric endpoint conventions.
-/

@[expose] public noncomputable section

namespace Wormholes.FermionParityPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The homogeneous coefficient of `i^F`. -/
def coefficient (p : Bool) : ℂ := if p then Complex.I else 1

/-- The bounded operator `i^F = P_even + i P_odd`. -/
def phaseMap (grading : Grading H) : H →L[ℂ] H :=
  grading.component false + Complex.I • grading.component true

/-- The inverse phase `P_even - i P_odd`. -/
def inverseMap (grading : Grading H) : H →L[ℂ] H :=
  grading.component false + (-Complex.I) • grading.component true

@[simp] theorem phaseMap_apply (grading : Grading H) (x : H) :
    phaseMap grading x = grading.component false x + Complex.I • grading.component true x := rfl

@[simp] theorem inverseMap_apply (grading : Grading H) (x : H) :
    inverseMap grading x = grading.component false x + (-Complex.I) • grading.component true x := rfl

theorem phaseMap_homogeneous (grading : Grading H) {p : Bool} {x : H}
    (hx : grading.Homogeneous p x) : phaseMap grading x = coefficient p • x := by
  rw [phaseMap_apply,grading.component_of_homogeneous hx,grading.component_of_homogeneous hx]
  cases p <;> simp [coefficient]

theorem inverseMap_homogeneous (grading : Grading H) {p : Bool} {x : H}
    (hx : grading.Homogeneous p x) : inverseMap grading x = star (coefficient p) • x := by
  rw [inverseMap_apply,grading.component_of_homogeneous hx,grading.component_of_homogeneous hx]
  cases p <;> simp [coefficient]

@[simp] theorem component_phaseMap (grading : Grading H) (p : Bool) (x : H) :
    grading.component p (phaseMap grading x) = coefficient p • grading.component p x := by
  rw [phaseMap_apply,map_add,map_smul,grading.component_component,grading.component_component]
  cases p <;> simp [coefficient]

@[simp] theorem component_inverseMap (grading : Grading H) (p : Bool) (x : H) :
    grading.component p (inverseMap grading x) = star (coefficient p) • grading.component p x := by
  rw [inverseMap_apply,map_add,map_smul,grading.component_component,grading.component_component]
  cases p <;> simp [coefficient]

@[simp] theorem inverse_phase (grading : Grading H) (x : H) : inverseMap grading (phaseMap grading x) = x := by
  simp only [inverseMap_apply,component_phaseMap,coefficient,Bool.false_eq_true,
    ite_false,ite_true,one_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg]
  simpa only [one_smul] using grading.components_sum x

@[simp] theorem phase_inverse (grading : Grading H) (x : H) : phaseMap grading (inverseMap grading x) = x := by
  simp only [phaseMap_apply,component_inverseMap,coefficient,Bool.false_eq_true,
    ite_false,ite_true,star_one,one_smul,Complex.star_def,
    Complex.conj_I,smul_smul,mul_neg,Complex.I_mul_I,neg_neg]
  simpa only [one_smul] using grading.components_sum x

theorem phaseMap_norm (grading : Grading H) (x : H) : ‖phaseMap grading x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have ho : inner ℂ (grading.component false x) (Complex.I • grading.component true x) = 0 := by
    rw [inner_smul_right,grading.components_orthogonal,mul_zero]
  rw [phaseMap_apply]
  calc
    _ = ‖grading.component false x‖ ^ 2 + ‖Complex.I • grading.component true x‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    _ = ‖grading.component false x‖ ^ 2 + ‖grading.component true x‖ ^ 2 := by
      rw [norm_smul,Complex.norm_I,one_mul]
    _ = ‖x‖ ^ 2 := (grading.norm_sq_components x).symm

/-- The complex unitary `i^F`, without any finite-dimensional assumption. -/
def phase (grading : Grading H) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { (phaseMap grading).toLinearMap with
      invFun := inverseMap grading
      left_inv := inverse_phase grading
      right_inv := phase_inverse grading }
  norm_map' := phaseMap_norm grading

@[simp] theorem phase_apply (grading : Grading H) (x : H) : phase grading x = phaseMap grading x := rfl

@[simp] theorem phase_symm_apply (grading : Grading H) (x : H) :
    (phase grading).symm x = inverseMap grading x := rfl

theorem phase_homogeneous (grading : Grading H) {p : Bool} {x : H}
    (hx : grading.Homogeneous p x) : phase grading x = coefficient p • x :=
  phaseMap_homogeneous grading hx

theorem parity_components (grading : Grading H) (x : H) :
    grading.parity x = grading.component false x - grading.component true x := by
  have he := congrArg grading.parity (grading.components_sum x)
  rw [map_add,show grading.parity (grading.component false x) = grading.component false x from
    grading.homogeneous_component false x,
    show grading.parity (grading.component true x) = -grading.component true x from
      grading.homogeneous_component true x] at he
  simpa only [sub_eq_add_neg] using he.symm

/-- The target phase squares to fermion parity. -/
theorem phase_square (grading : Grading H) (x : H) : phase grading (phase grading x) = grading.parity x := by
  rw [phase_apply,phaseMap_apply,phase_apply,component_phaseMap,component_phaseMap]
  simp only [coefficient,Bool.false_eq_true,ite_false,ite_true,one_smul,
    smul_smul,Complex.I_mul_I,neg_one_smul]
  simpa only [sub_eq_add_neg] using (parity_components grading x).symm

theorem phase_square_equiv (grading : Grading H) : (phase grading).trans (phase grading) = grading.parity := by
  ext x
  exact phase_square grading x

/-- On a Hilbert space the operator adjoint is exactly the inverse phase. -/
theorem phase_adjoint [CompleteSpace H] (grading : Grading H) :
    (phaseMap grading).adjoint = inverseMap grading := by
  exact LinearIsometryEquiv.adjoint_eq_symm (phase grading)

theorem phase_star [CompleteSpace H] (grading : Grading H) : star (phaseMap grading) = inverseMap grading :=
  phase_adjoint grading

end Wormholes.FermionParityPhase

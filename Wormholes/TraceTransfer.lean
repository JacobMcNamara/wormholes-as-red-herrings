module

public import Wormholes.TraceDensity

/-!
# Transfer of positive trace functionals

A star algebra homomorphism transports a positive matrix trace functional
to a positive trace functional represented inside the source subalgebra.
-/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Wormholes.TraceDensity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem representative_selfadjoint (D : StarSubalgebra ℂ (Matrix ι ι ℂ))
    (φ : D →⋆ₐ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ) (hM : IsSelfAdjoint M)
    (X : D) (hX : ∀ y : D, (X.val * y.val).trace = (M * φ y).trace) :
    IsSelfAdjoint X.val := by
  have hstar : star X = X := by
    apply dualMap_injective D
    ext y
    change (star X.val * y.val).trace = (X.val * y.val).trace
    rw [hX y]
    calc
      (star X.val * y.val).trace = star ((X.val * (star y).val).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        change (X.valᴴ * y.val).trace = ((y.valᴴ)ᴴ * X.valᴴ).trace
        rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      _ = star ((M * φ (star y)).trace) := congrArg star (hX (star y))
      _ = (M * φ y).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        change (star (φ (star y)) * star M).trace = _
        rw [map_star, star_star, hM.star_eq, Matrix.trace_mul_comm]
  exact congrArg Subtype.val hstar

theorem transfer_trace_nonneg (D : StarSubalgebra ℂ (Matrix ι ι ℂ))
    (φ : D →⋆ₐ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ) (hM : M.PosSemidef)
    (y : D) (hy : (0 : Matrix ι ι ℂ) ≤ y.val) : 0 ≤ (M * φ y).trace := by
  have : IsClosed (D : Set (Matrix ι ι ℂ)) :=
    D.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have hφ : (φ y).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (map_nonneg φ (show (0 : D) ≤ y from hy))
  have hn := (hφ.mul_mul_conjTranspose_same (CFC.sqrt M)).trace_nonneg
  have hs : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).star_eq
  rw [hs, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self M hM.nonneg] at hn
  exact hn

/-- A positive matrix trace functional pulls back to a positive representative. -/
theorem positive_transfer (D : StarSubalgebra ℂ (Matrix ι ι ℂ))
    (φ : D →⋆ₐ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ) (hM : M.PosSemidef) :
    ∃ X : D, X.val.PosSemidef ∧ ∀ y : D,
      (X.val * y.val).trace = (M * φ y).trace := by
  let L : Module.Dual ℂ D :=
    { toFun := fun y => (M * φ y).trace
      map_add' y z := by simp [mul_add]
      map_smul' a y := by simp }
  let X : D := (dualEquiv D).symm L
  have hX : ∀ y : D, (X.val * y.val).trace = (M * φ y).trace :=
    dualEquiv_spec D L
  refine ⟨X, ?_, hX⟩
  apply positive_from_subalgebra_trace D X.val X.property
    (representative_selfadjoint D φ M hM.isHermitian X hX)
  intro y hy hpos
  change (X.val * (⟨y, hy⟩ : D).val).trace ≥ 0
  rw [hX]
  exact transfer_trace_nonneg D φ M hM ⟨y, hy⟩ hpos

end Wormholes.TraceDensity

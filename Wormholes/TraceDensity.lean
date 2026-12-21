module
public import Mathlib

/-!
# Trace duality on finite-dimensional matrix star subalgebras

The ordinary trace pairing represents each complex linear functional
uniquely in the subalgebra. Positivity on positive test matrices in
the subalgebra detects positivity of a self-adjoint representative.
-/

@[expose] public noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace Wormholes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positive_from_subalgebra_trace (D : StarSubalgebra ℂ (Matrix ι ι ℂ))
    (X : Matrix ι ι ℂ) (hx : X ∈ D) (h : IsSelfAdjoint X)
    (ht : ∀ y ∈ D, (0 : Matrix ι ι ℂ) ≤ y → 0 ≤ (X * y).trace) :
    X.PosSemidef := by
  have hclosed : IsClosed (D : Set (Matrix ι ι ℂ)) :=
    D.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have hm : X⁻ ∈ D := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hx
  have he : X * X⁻ = -(star (X⁻) * X⁻) := by
    have hs := (CFC.negPart_nonneg X).isSelfAdjoint
    rw [hs.star_eq]
    nth_rw 1 [← CFC.posPart_sub_negPart X h]
    rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
  have hn := ht _ hm (CFC.negPart_nonneg X)
  rw [he, Matrix.trace_neg, neg_nonneg] at hn
  have hp := Matrix.posSemidef_conjTranspose_mul_self (X⁻)
  have h0 := hp.trace_eq_zero_iff.mp (le_antisymm hn hp.trace_nonneg)
  apply Matrix.nonneg_iff_posSemidef.mp
  exact (CFC.negPart_eq_zero_iff X h).mp (star_mul_self_eq_zero.mp h0)


namespace TraceDensity

variable (D : StarSubalgebra ℂ (Matrix ι ι ℂ))

def dualMap : D →ₗ[ℂ] Module.Dual ℂ D where
  toFun x :=
    { toFun y := (x.val * y.val).trace
      map_add' y z := by simp [mul_add]
      map_smul' a y := by simp }
  map_add' x y := by ext z; simp [add_mul]
  map_smul' a x := by ext z; simp

theorem dualMap_injective : Function.Injective (dualMap D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have ht := DFunLike.congr_fun hx (star x)
  change (x.val * x.valᴴ).trace = 0 at ht
  rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at ht
  exact Subtype.ext ht

local instance : FiniteDimensional ℂ D :=
  inferInstanceAs (FiniteDimensional ℂ D.toSubalgebra.toSubmodule)

noncomputable def dualEquiv : D ≃ₗ[ℂ] Module.Dual ℂ D :=
  LinearEquiv.ofBijective (dualMap D) ⟨dualMap_injective D,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp (dualMap_injective D)⟩

theorem dualEquiv_spec (L : Module.Dual ℂ D) (y : D) :
    (((dualEquiv D).symm L).val * y.val).trace = L y :=
  DFunLike.congr_fun ((dualEquiv D).apply_symm_apply L) y

end TraceDensity

end Wormholes

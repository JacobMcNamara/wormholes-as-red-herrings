module

public import Wormholes.PinPlusClifford

/-!
# Faithfulness of the Clifford inclusion under orthogonal stabilization

Projecting onto the first summand need not preserve the quadratic form.
First change the form to the pullback from the first summand. The
contraction term in this change vanishes on each left generator, giving
a linear retraction of the induced algebra homomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable (V D : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

local notation "W" => WithLp 2 (V × D)

def leftFormIsometry : form V →qᵢ form W where
  toFun := left
  map_add' x y := by simp [left, ← WithLp.toLp_add]
  map_smul' c x := by simp [left, ← WithLp.toLp_smul]
  map_app' x := by simp [form_apply, left]

/-- The ordinary Clifford algebra inclusion into the stabilized space. -/
def includeLeft : CliffordAlgebra (form V) →ₐ[ℝ] CliffordAlgebra (form W) :=
  CliffordAlgebra.map (leftFormIsometry V D)

theorem includeLeft_ι (v : V) :
    includeLeft V D (ι _ v) = ι _ (left v) :=
  CliffordAlgebra.map_apply_ι (leftFormIsometry V D) v

namespace Inclusion

def firstForm : QuadraticForm ℝ W :=
  (form V).comp (WithLp.fstₗ 2 ℝ V D)

def firstProjection : firstForm V D →qᵢ form V where
  toLinearMap := WithLp.fstₗ 2 ℝ V D
  map_app' _ := rfl

def correction : LinearMap.BilinForm ℝ W :=
  (innerₗ V).compl₁₂ (WithLp.fstₗ 2 ℝ V D) (WithLp.fstₗ 2 ℝ V D) - innerₗ W

theorem correction_form :
    (correction V D).toQuadraticMap = firstForm V D - form W := by
  ext x
  rfl

private theorem correction_left (v : V) : correction V D (left v) = 0 := by
  ext x
  change inner ℝ v x.fst - inner ℝ (left v : W) x = 0
  simp [WithLp.prod_inner_apply, left]

end Inclusion

open Inclusion

/-- A linear retraction of the Clifford inclusion. -/
def retractLeft : CliffordAlgebra (form W) →ₗ[ℝ] CliffordAlgebra (form V) :=
  (CliffordAlgebra.map (firstProjection V D)).toLinearMap.comp
    (changeForm (correction_form V D))

theorem retractLeft_includeLeft (x : CliffordAlgebra (form V)) :
    retractLeft V D (includeLeft V D x) = x := by
  unfold retractLeft
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, LinearMap.comp_apply, changeForm_algebraMap,
      AlgHom.toLinearMap_apply, AlgHom.commutes]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hx ⊢
    rw [map_mul, includeLeft_ι, changeForm_ι_mul, correction_left, map_zero,
      LinearMap.zero_apply, sub_zero, map_mul, CliffordAlgebra.map_apply_ι, hx]
    rfl

theorem includeLeft_injective : Function.Injective (includeLeft V D) :=
  Function.LeftInverse.injective (retractLeft_includeLeft V D)

end Wormholes.PinPlus

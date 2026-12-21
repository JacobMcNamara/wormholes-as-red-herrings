module

public import Wormholes.PinPlusClifford

/-!
# Clifford multiplication for stabilization by three copies of a line

The product of any two reflection lifts is the original even product
inside the larger algebra. Hence the positive Clifford relation holds
on every vector, independent of its length.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "i" => ι (form V)
local notation "j" => ι (form (Stabilized V L))

private theorem two_rotations {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y a b c : E) (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1) (hc : inner ℝ c c = 1)
    (hya : inner ℝ y a = 0) (hyb : inner ℝ y b = 0) (hyc : inner ℝ y c = 0)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) :
    cliffordProduct x a * cliffordProduct b c * (cliffordProduct y a * cliffordProduct b c) =
      ι (form E) x * ι (form E) y := by
  have h : cliffordProduct x a * cliffordProduct y a = -(ι (form E) x * ι (form E) y) := by
    rw [cliffordProduct, cliffordProduct, mul_assoc, ← mul_assoc (ι _ a), vector_swap hya, neg_mul, mul_neg,
      mul_assoc (ι _ y), vector_sq ha, mul_one]
  rw [mul_assoc, ← mul_assoc (cliffordProduct b c), cliffordProduct_comm hyb hyc hab hac,
    mul_assoc (cliffordProduct y a),
    cliffordProduct_sq hb hc hbc, mul_neg_one, mul_neg, h, neg_neg]

theorem rho_mul (v w : V) (unitVector : L) (hd : ‖unitVector‖ = 1) :
    rho v unitVector * rho w unitVector = j (left v) * j (left w) := by
  apply two_rotations
  all_goals simp [left, right, hd]

def rhoLinear (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (unitVector : L) :
    V →ₗ[ℝ] C[Stabilized V L] where
  toFun v := rho v unitVector
  map_add' v w := by
    have h : (left (v + w) : Stabilized V L) = left v + left w := by
      simp only [left, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    simp only [rho, cliffordProduct, h, map_add, add_mul]
  map_smul' r v := by
    have h : (left (r • v) : Stabilized V L) = r • left v := by
      simp only [left, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
    simp only [rho, cliffordProduct, h, map_smul, smul_mul_assoc, RingHom.id_apply]

theorem rhoLinear_sq (unitVector : L) (hd : ‖unitVector‖ = 1) (v : V) :
    rhoLinear V unitVector v * rhoLinear V unitVector v = algebraMap ℝ C[StabilizedSpace] (form V v) := by
  change rho v unitVector * rho v unitVector = _
  rw [rho_mul v v unitVector hd, ι_sq_scalar]
  simp [form_apply, left]

/-- The Clifford algebra homomorphism giving the stabilized lift. -/
def stabilize (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (unitVector : L) (hd : ‖unitVector‖ = 1) : C[V] →ₐ[ℝ] C[Stabilized V L] :=
  CliffordAlgebra.lift (form V) ⟨rhoLinear V unitVector, rhoLinear_sq unitVector hd⟩

theorem stabilize_ι (unitVector : L) (hd : ‖unitVector‖ = 1) (v : V) :
    stabilize V unitVector hd (i v) = rho v unitVector :=
  lift_ι_apply (rhoLinear V unitVector) (rhoLinear_sq unitVector hd) v

theorem stabilize_pair (unitVector : L) (hd : ‖unitVector‖ = 1) (v w : V) :
    stabilize V unitVector hd (i v * i w) = j (left v) * j (left w) := by
  rw [map_mul, stabilize_ι, stabilize_ι, rho_mul v w unitVector hd]

end Wormholes.PinPlus

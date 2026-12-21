module

public import Wormholes.TensoratorTests

/-!
# Complex signals of real bilinear tests

A pair of real test vectors records the real and imaginary parts of one
complex signal. Symmetric coordinate operators can be moved to its target.
-/

@[expose] public noncomputable section

namespace Wormholes.ComplexCoordinates

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Combine the two real pairings into a complex-valued real linear signal. -/
def signal (y : V) : (V × V) →ₗ[ℝ] ℂ where
  toFun z := (b z.1 y : ℂ) + Complex.I * (b z.2 y : ℂ)
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      Complex.ofReal_add]
    ring
  map_smul' r z := by
    change (b (r • z.1) y : ℂ) + Complex.I * (b (r • z.2) y : ℂ) =
      (r : ℂ) * ((b z.1 y : ℂ) + Complex.I * (b z.2 y : ℂ))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

@[simp] theorem signal_apply (y : V) (z : V × V) :
    signal b y z = (b z.1 y : ℂ) + Complex.I * (b z.2 y : ℂ) := rfl

theorem signal_target_add (y y' : V) (z : V × V) :
    signal b (y+y') z = signal b y z + signal b y' z := by
  simp only [signal_apply, map_add, Complex.ofReal_add]
  ring

theorem signal_target_sub (y y' : V) (z : V × V) :
    signal b (y-y') z = signal b y z - signal b y' z := by
  simp only [signal_apply, map_sub, Complex.ofReal_sub]
  ring

theorem signal_eq_zero_iff (y : V) (z : V × V) :
    signal b y z = 0 ↔ b z.1 y = 0 ∧ b z.2 y = 0 := by
  rw [Complex.ext_iff]
  simp [signal]

theorem signal_constant (y v : V) (c : ℂ) :
    signal b y (constantVec v c) = c * (b v y : ℂ) := by
  apply Complex.ext <;> simp [signal, constantVec, Complex.mul_re, Complex.mul_im]

theorem signal_entry (y : V) (X : E × Bool → Module.End ℝ V)
    (hs : ∀ i x y, b (X i x) y = b x (X i y)) (e : E) (z : V × V) :
    signal b y (timesEntry X z e) =
      signal b (X (e,false) y) z + Complex.I * signal b (X (e,true) y) z := by
  apply Complex.ext <;> simp [signal, timesEntry, hs] <;> ring

theorem signal_adjoint (y : V) (X : E × Bool → Module.End ℝ V)
    (hs : ∀ i x y, b (X i x) y = b x (X i y)) (e : E) (v : V) :
    signal b y (adjointVec X v e) =
      signal b (X (e,false) y) (v,0) - Complex.I * signal b (X (e,true) y) (v,0) := by
  apply Complex.ext <;> simp [signal, adjointVec, hs]

end Wormholes.ComplexCoordinates

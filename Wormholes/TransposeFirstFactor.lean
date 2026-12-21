module

public import Wormholes.MixedPowers

/-!
# Moving a probe factor across a rectangular word matrix

Split the output word into its leading letter and tail, then move that
letter to the input. The operation preserves the Hermitian trace pairing
and conjugates the moved factor of a product probe.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Move the first output letter to a separate input of a rectangular word matrix. -/
def transposeFirstFactor (d n m : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin m → Fin d) ℂ) :
    Matrix (Fin n → Fin d) ((Fin m → Fin d) × Fin d) ℂ :=
  matrixDualizeFirstOutput (Fin m → Fin d) (Fin n → Fin d) (Fin d)
    (M.submatrix (Fin.consEquiv (n := n) (fun _ => Fin d)) id)

@[simp]
theorem transposeFirstFactor_apply (d n m : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin m → Fin d) ℂ)
    (x : Fin n → Fin d) (y : Fin m → Fin d) (v : Fin d) :
    transposeFirstFactor d n m M x (y, v) = M (Fin.cons v x) y := rfl

/-- Moving an output letter preserves the Hermitian trace pairing. -/
theorem transposeFirstFactor_pairing (d n m : ℕ)
    (M N : Matrix (Fin (n + 1) → Fin d) (Fin m → Fin d) ℂ) :
    ((transposeFirstFactor d n m M)ᴴ * transposeFirstFactor d n m N).trace = (Mᴴ * N).trace := by
  unfold transposeFirstFactor
  rw [matrixDualizeFirstOutput_pairing, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The moved output probe becomes a conjugated input probe. -/
theorem transposeFirstFactor_vector (d n m : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin m → Fin d) ℂ)
    (a : (Fin n → Fin d) → ℂ) (b : (Fin m → Fin d) → ℂ) (w : Fin d → ℂ) :
    star (tensorVector d n w a) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (transposeFirstFactor d n m M).mulVec (productVector b (star w)) := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin d)
  rw [TracePairingData.rows_vector e]
  have hw : tensorVector d n w a ∘ e = productVector w a := by
    funext z
    exact tensorVector_cons d n w a z.1 z.2
  rw [hw]
  exact matrixDualizeFirstOutput_vector (M.submatrix e id) a b w

end Wormholes

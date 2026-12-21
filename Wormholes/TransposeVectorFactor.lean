module

public import Wormholes.TransposeDualFactor

/-!
# Moving a dual probe through an output equivalence

An equivalence identifying the output with a product extends the
dual probe move. Reindexing preserves its trace pairing and transports
the probe by the inverse equivalence.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Identify the output with a product and move its leading factor to the input. -/
def transposeVectorFactor (B I J K : Type*) (e : ℂ) (σ : B × I ≃ K)
    (M : Matrix (K × B) J ℂ) : Matrix (I × B) (J × B) ℂ :=
  transposeDualFactor B I J e (M.submatrix (Equiv.prodCongr σ (Equiv.refl B)) id)

@[simp]
theorem transposeVectorFactor_apply (B I J K : Type*) (e : ℂ) (σ : B × I ≃ K)
    (M : Matrix (K × B) J ℂ) (i : I) (a : B) (j : J) (b : B) :
    transposeVectorFactor B I J K e σ M (i, a) (j, b) = e * M (σ (b, i), a) j := rfl

/-- The shifted dual probe move preserves the Hermitian trace pairing. -/
theorem transposeVectorFactor_pairing (B I J K : Type*)
    [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    (e : ℂ) (σ : B × I ≃ K) (he : e ^ 2 = 1) (M N : Matrix (K × B) J ℂ) :
    ((transposeVectorFactor B I J K e σ M)ᴴ * transposeVectorFactor B I J K e σ N).trace =
      (Mᴴ * N).trace := by
  unfold transposeVectorFactor
  rw [transposeDualFactor_pairing B I J e he, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The input probe is transported by the inverse output equivalence. -/
theorem transposeVectorFactor_vector (B I J K : Type*)
    [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    (e : ℂ) (σ : B × I ≃ K) (he : e ^ 2 = 1) (M : Matrix (K × B) J ℂ)
    (a : I × B → ℂ) (b : J → ℂ) (w : B → ℂ) :
    star ((e • (productVector w a ∘ Equiv.prodAssoc B I B)) ∘
      (Equiv.prodCongr σ (Equiv.refl B)).symm) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (transposeVectorFactor B I J K e σ M).mulVec (productVector b (star w)) := by
  let τ := Equiv.prodCongr σ (Equiv.refl B)
  have hreindex (c : (B × I) × B → ℂ) :
      star (c ∘ τ.symm) ⬝ᵥ M.mulVec b =
        star c ⬝ᵥ (M.submatrix τ id).mulVec b := by
    simpa only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.submatrix_apply,
      id_eq, Function.comp_apply, Equiv.symm_apply_apply] using
      (τ.sum_comp (fun z => star ((c ∘ τ.symm) z) * M.mulVec b z)).symm
  rw [hreindex]
  exact transposeDualFactor_vector B I J e he (M.submatrix τ id) a b w

/-- A shifted leading adjoint is the crossed adjoint after reindexing its input. -/
theorem transposeVectorFactor_leading (B I J K : Type*) (e : ℂ) (σ : B × I ≃ K)
    (p : Matrix (B × J) K ℂ) :
    transposeVectorFactor B I J K e σ (matrixDualizeFirstOutput K J B p)ᴴ =
      e • matrixPartialTranspose J I B (p.submatrix id σ)ᴴ := rfl

/-- Reindexing by the inverse equivalence cancels the shift in a leading adjoint. -/
theorem transposeVectorFactor_inverse (B I J K : Type*) (e : ℂ) (σ : B × I ≃ K)
    (q : Matrix (B × J) (B × I) ℂ) :
    transposeVectorFactor B I J K e σ (matrixDualizeFirstOutput K J B (q.submatrix id σ.symm))ᴴ =
      e • matrixPartialTranspose J I B qᴴ := by
  rw [transposeVectorFactor_leading]
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp,
    Matrix.submatrix_id_id]

end Wormholes

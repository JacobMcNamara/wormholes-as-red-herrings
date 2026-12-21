module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace

/-!
# Unitary operators from rectangular matrices

The row and column types can differ. We keep the product in action
order and identify the linear trace with the sum of the diagonal entries.
-/

@[expose] public noncomputable section

namespace Wormholes
variable {I J : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem matrix_cancel (M : Matrix J I ℂ) (N : Matrix I J ℂ) (h : N * M = 1)
    (x : EuclideanSpace ℂ I) :
    N.toEuclideanLin (M.toEuclideanLin x) = x := by
  change (Matrix.toLpLin 2 2 N ∘ₗ Matrix.toLpLin 2 2 M) x = x
  rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]

def coordinateUnitary (M : Matrix J I ℂ)
    (h : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ J where
  toLinearEquiv := LinearEquiv.ofLinearMap M.toEuclideanLin M.conjTranspose.toEuclideanLin
    (LinearMap.ext (matrix_cancel _ _ h.2)) (LinearMap.ext (matrix_cancel _ _ h.1))
  norm_map' x := by
    change ‖M.toEuclideanLin x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, matrix_cancel _ _ h.1,
      ← norm_eq_sqrt_re_inner]

theorem coordinateUnitary_apply (M : Matrix J I ℂ)
    (h : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1)
    (x : EuclideanSpace ℂ I) (j : J) :
    coordinateUnitary M h x j = M.mulVec (fun i => x i) j := rfl

theorem coordinateUnitary_inverse (M : Matrix J I ℂ) (N : Matrix I J ℂ)
    (h : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1)
    (k : N.conjTranspose * N = 1 ∧ N * N.conjTranspose = 1)
    (hm : N * M = 1) (x : EuclideanSpace ℂ I) :
    coordinateUnitary N k (coordinateUnitary M h x) = x :=
  matrix_cancel _ _ hm x

theorem coordinateUnitary_trace (M : Matrix I I ℂ)
    (h : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) :
    LinearMap.trace ℂ _ (coordinateUnitary M h).toLinearEquiv.toLinearMap = M.trace :=
  M.trace_toLin_eq (EuclideanSpace.basisFun I ℂ).toBasis

end Wormholes

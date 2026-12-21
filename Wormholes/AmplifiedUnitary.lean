module

public import Wormholes.AmplifiedMatrix
public import Wormholes.CoordinateUnitary

/-!
# Unitarity after repeating coordinates of equal-dimensional labels
-/

@[expose] public noncomputable section

namespace Wormholes
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem amplifyMatrix_unitary (d : I → ℕ) (e : J → ℕ) (M : Matrix J I ℂ)
    (hM : ∀ j i, d i ≠ e j → M j i = 0)
    (hu : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) :
    (amplifyMatrix d e M).conjTranspose * amplifyMatrix d e M = 1 ∧
      amplifyMatrix d e M * (amplifyMatrix d e M).conjTranspose = 1 := by
  have hM' : ∀ i j, e j ≠ d i → M.conjTranspose i j = 0 := by
    intro i j h
    rw [Matrix.conjTranspose_apply, hM _ _ h.symm, star_zero]
  rw [amplifyMatrix_conjTranspose, ← amplifyMatrix_mul d e d _ _ hM,
    ← amplifyMatrix_mul e d e _ _ hM', hu.1, hu.2,
    amplifyMatrix_one, amplifyMatrix_one]
  exact ⟨rfl, rfl⟩


def amplifyEquiv (d : I → ℕ) (e : J → ℕ) (M : Matrix J I ℂ)
    (hM : ∀ j i, d i ≠ e j → M j i = 0)
    (hu : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) :=
  coordinateUnitary _ (amplifyMatrix_unitary d e M hM hu)

theorem amplifyEquiv_inverse (d : I → ℕ) (e : J → ℕ) (M : Matrix J I ℂ)
    (N : Matrix I J ℂ)
    (hM : ∀ j i, d i ≠ e j → M j i = 0)
    (hN : ∀ i j, e j ≠ d i → N i j = 0)
    (hu : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1)
    (hv : N.conjTranspose * N = 1 ∧ N * N.conjTranspose = 1)
    (h : N * M = 1) (x : EuclideanSpace ℂ (Σ i, Fin (d i))) :
    amplifyEquiv e d N hN hv (amplifyEquiv d e M hM hu x) = x := by
  refine coordinateUnitary_inverse _ _ _ _ ?_ x
  rw [← amplifyMatrix_mul d e d _ _ hM, h, amplifyMatrix_one]

theorem amplifyEquiv_trace (d : I → ℕ) (M : Matrix I I ℂ)
    (hM : ∀ j i, d i ≠ d j → M j i = 0)
    (hu : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) :
    LinearMap.trace ℂ _ (amplifyEquiv d d M hM hu).toLinearEquiv.toLinearMap =
      ∑ i, M i i * (d i : ℂ) :=
  (coordinateUnitary_trace _ _).trans (amplifyMatrix_trace d M)

theorem amplifyEquiv_apply (d : I → ℕ) (e : J → ℕ) (M : Matrix J I ℂ)
    (hM : ∀ j i, d i ≠ e j → M j i = 0)
    (hu : M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1)
    (x : EuclideanSpace ℂ (Σ i, Fin (d i))) (q : Σ j, Fin (e j)) :
    amplifyEquiv d e M hM hu x q =
      ∑ i, if hz : q.2.val < d i then M q.1 i * x ⟨i, ⟨q.2.val,hz⟩⟩ else 0 :=
  amplifyMatrix_mulVec d e M (fun k => x k) q

end Wormholes

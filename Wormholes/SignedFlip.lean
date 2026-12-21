module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Signed swaps of Euclidean coordinates

Multiplying the coordinate transposition by a complex scalar whose square is
one gives a unitary involution. On equal factors its trace is that scalar
times the number of coordinates in one factor.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Wormholes

/-- The coordinate transposition, multiplied by a scalar of square one. -/
def signedFlip (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : ℂ) (he : e ^ 2 = 1) :
    EuclideanSpace ℂ (I × J) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (J × I) where
  toLinearEquiv :=
    { toFun := fun x => e • LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm I J) x
      invFun := fun x => e • LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm J I) x
      left_inv := by
        intro x
        ext ij
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
          smul_eq_mul, ← mul_assoc, ← pow_two, he]
      right_inv := by
        intro x
        ext ji
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
          smul_eq_mul, ← mul_assoc, ← pow_two, he]
      map_add' := by
        intro x y
        simp only [map_add, smul_add]
      map_smul' := by
        intro c x
        simp only [map_smul, smul_smul, RingHom.id_apply]
        rw [mul_comm] }
  norm_map' := by
    intro x
    change ‖e • LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm I J) x‖ = ‖x‖
    have hen : ‖e‖ = 1 := by
      rcases sq_eq_one_iff.mp he with h | h <;> simp [h]
    rw [norm_smul, LinearIsometryEquiv.norm_map, hen, one_mul]

/-- The signed swap sends each standard basis vector to the swapped vector
with the prescribed scalar. -/
theorem signedFlip_single (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : ℂ) (he : e ^ 2 = 1)
    (i : I) (j : J) :
    signedFlip I J e he (EuclideanSpace.single (i, j) 1) =
      e • EuclideanSpace.single (j, i) 1 := by
  change e • LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm I J)
      (EuclideanSpace.single (i, j) 1) = _
  rw [EuclideanSpace.piLpCongrLeft_single]
  rfl

/-- Swapping twice with the same sign is the identity. -/
theorem signedFlip_inverse (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : ℂ) (he : e ^ 2 = 1)
    (x : EuclideanSpace ℂ (I × J)) :
    signedFlip J I e he (signedFlip I J e he x) = x :=
  (signedFlip I J e he).left_inv x

/-- Only diagonal pairs contribute to the trace of the signed swap. -/
theorem signedFlip_trace (I : Type*) [Fintype I] [DecidableEq I]
    (e : ℂ) (he : e ^ 2 = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (I × I))
        (signedFlip I I e he).toLinearEquiv.toLinearMap =
      e * (Fintype.card I : ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (I × I) ℂ),
    Fintype.sum_prod_type]
  simp only [EuclideanSpace.basisFun_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, signedFlip_single, inner_smul_right,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  simp [PiLp.single_apply, Prod.mk.injEq, eq_comm, mul_comm]

end Wormholes

module

public import Wormholes.IntervalNormalCompatibility

/-!
# The three Hermitian identities and their spin factors in normal coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

/-- Here `inverseDualIso` is covariant on changes of boundary identification, so the actual
contravariant dual of an isomorphism is its inverse. The words reached
by flipping a flag twice have the same point type. -/
def dualArrow {A B : SignedPoints} (u : normalOps.Iso A B) : normalOps.Iso B.dual A.dual :=
  Signed.inv (inverseDualIso (A := A) (B := B) u)

theorem bar_rho (A : SignedPoints) :
    normalBarIso (A := A) (B := A.bar.dual) (hermitian A) =
      Signed.comp (hermitian A.bar) (normalOps.twist A.bar) ∧
    normalBarIso (A := A) (B := A.bar.dual) (hermitian A) =
      Signed.comp (Signed.inv (hermitian A.dual)) (normalOps.twist A.bar) := by
  refine ⟨conjugate_hermitian A,?_⟩
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * (-1 * A.normalSign i) * -1 = ((-1 : ℤˣ)⁻¹ * -1)
    simp [Int.units_mul_self]

theorem dual_rho (A : SignedPoints) :
    dualArrow (A := A) (B := A.bar.dual) (hermitian A) =
      Signed.comp (Signed.inv (hermitian A.dual)) (normalOps.twist A.bar) ∧
    dualArrow (A := A) (B := A.bar.dual) (hermitian A) =
      Signed.comp (hermitian A.bar) (normalOps.twist A.bar) := by
  constructor <;> apply Signed.ext
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * -1)⁻¹ = ((-1 : ℤˣ)⁻¹ * -1)
    simp [Int.units_mul_self]
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * -1)⁻¹ = (-1 : ℤˣ) * -1
    simp [Int.units_mul_self]

theorem dual_bar_rho (A : SignedPoints) :
    dualArrow (A := A.bar) (B := A.bar.dual.bar) (normalBarIso (hermitian A)) =
      Signed.inv (hermitian A.bar.dual) ∧
    dualArrow (A := A.bar) (B := A.bar.dual.bar) (normalBarIso (hermitian A)) =
      hermitian A := by
  constructor <;> apply Signed.ext
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * (A.normalSign i * (-1 * A.normalSign i) * -1))⁻¹ =
      (-1 : ℤˣ)⁻¹
    simp [Int.units_mul_self]
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * (A.normalSign i * (-1 * A.normalSign i) * -1))⁻¹ = -1
    simp [Int.units_mul_self]

theorem theta_preserved (A : SignedPoints) :
    normalBarIso (normalOps.twist A) = normalOps.twist A.bar ∧
    dualArrow (normalOps.twist A) = normalOps.twist A.dual := by
  constructor <;> apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * A.normalSign i * -1 = -1
    rw [Int.units_mul_self,one_mul]
  · rfl
  · funext i
    change (A.normalSign i * A.normalSign i * -1)⁻¹ = -1
    simp [Int.units_mul_self]

end Wormholes.PinPair.IntervalModel.NormalConjugation

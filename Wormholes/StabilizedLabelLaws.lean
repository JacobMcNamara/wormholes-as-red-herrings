module

public import Wormholes.StabilizedLabel

/-!
# Conjugation and duality in sign coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
open scoped ComplexConjugate

@[simp] theorem axis_bar (A : Point) : axis (bar A) = axis A := rfl

theorem signedIso_bar (A B : Point) (s : ℤˣ) :
    barIso (signedIso A B s) =
      signedIso (bar A) (bar B) ((xFlag A * xFlag B) * ((dFlag A * dFlag B) * s)) := by
  apply Iso.ext
  simp only [barIso_label, signedIso_label, Units.val_mul, Int.cast_mul,
    xFlag_cast, dFlag_cast, axis_bar]
  rcases A with ⟨ax,ad⟩
  rcases B with ⟨bx,bd⟩
  cases ad <;> cases bd <;>
    simp [axis, normal, PinPoint.sign, Complex.div_I, mul_comm, mul_left_comm, mul_assoc]

theorem signedIso_dual (A B : Point) (s : ℤˣ) :
    inverseDualIso (signedIso A B s) =
      signedIso (dual A) (dual B) ((dFlag A * dFlag B) * s) := by
  apply Iso.ext
  simp only [inverseDualIso_label, signedIso_label, Units.val_mul, Int.cast_mul, dFlag_cast]
  rcases A with ⟨ax,ad⟩
  rcases B with ⟨bx,bd⟩
  cases ad <;> cases bd <;>
    simp [axis, dual, normal, PinPoint.sign, Complex.div_I, mul_comm]

@[simp] theorem signedIso_rho (A : Point) :
    signedIso A (dual (bar A)) (xFlag A) = rho A := by
  apply Iso.ext
  simp only [signedIso_label, xFlag_cast, rho_label, rhoLabel]
  rcases A with ⟨x,d⟩
  cases d <;>
    simp [axis, dual, bar, normal, PinPoint.sign, Complex.div_I, mul_comm]

@[simp] theorem signedIso_twist (A : Point) : signedIso A A (-1) = twist A := by
  apply Iso.ext
  simp

@[simp] theorem signedIso_reflection (A : Point) : signedIso A (bar A) 1 = reflection A := by
  apply Iso.ext
  simp

end Wormholes.PinPair

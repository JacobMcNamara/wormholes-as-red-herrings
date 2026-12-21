module

public import Wormholes.PinTestLine

/-!
# The natural antiunitary with square equal to the frame twist
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
namespace Test

open scoped ComplexConjugate

/-- The gauge at the starting point multiplies complex conjugation. -/
def conjugate (X : Point) : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun z := PinPoint.gauge X * conj z
  invFun z := PinPoint.gauge X * conj z
  left_inv z := by
    dsimp only
    rw [map_mul, gauge_conj, starRingEnd_self_apply, ← mul_assoc, gauge_mul_self, one_mul]
  right_inv z := by
    dsimp only
    rw [map_mul, gauge_conj, starRingEnd_self_apply, ← mul_assoc, gauge_mul_self, one_mul]
  map_add' x y := by rw [map_add, mul_add]
  map_smul' a z := by
    change PinPoint.gauge X * conj (a*z) = conj a * (PinPoint.gauge X * conj z)
    rw [map_mul]; ring
  norm_map' z := by
    change ‖PinPoint.gauge X * conj z‖ = ‖z‖
    rw [norm_mul, Complex.norm_conj]
    unfold PinPoint.gauge sign
    split <;> simp

theorem conjugate_natural {X Y : Point} (f : Iso X Y) (z : ℂ) :
    oddLine.map (barIso f) (conjugate X z) = conjugate Y (oddLine.map f z) := by
  change (barIso f).label * (PinPoint.gauge X * conj z) =
    PinPoint.gauge Y * conj (f.label * z)
  rw [barIso_label, map_mul]
  calc
    _ = PinPoint.gauge X ^ 2 * (PinPoint.gauge Y * (conj f.label * conj z)) := by ring
    _ = _ := by rw [gauge_sq, one_mul]

theorem conjugate_twice (X : Point) (z : ℂ) :
    conjugate (bar X) (conjugate X z) = oddLine.map (twist X) z := by
  change PinPoint.gauge (bar X) * conj (PinPoint.gauge X * conj z) = (twist X).label * z
  rw [gauge_bar, map_mul, gauge_conj, starRingEnd_self_apply, ← mul_assoc, neg_mul,
    gauge_mul_self, twist_label]

end Test
end Wormholes.PinPair

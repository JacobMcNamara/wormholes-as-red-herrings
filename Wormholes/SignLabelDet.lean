module

public import Wormholes.SignLabels
public import Wormholes.SignCharacter

/-!
# Determinants of changes of boundary identification

Equal point counts make the two reversal signs cancel. Conjugation adds
the pair of gauge products. The Hermitian structure fixes every point.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.SignedPoints

variable (A B : SignedPoints)

theorem det_flipDual (f : Signed A.pt B.pt) :
    A.ord.det B.ord (flipDual (A := A) (B := B) f) = A.dualSign * B.dualSign * A.ord.det B.ord f := by
  have hn : A.pointCount = B.pointCount := A.ord.size_eq B.ord f.pointEquiv
  have ht : A.dualSign * B.dualSign = A.normalSignProduct * B.normalSignProduct := by
    rw [dualSign, dualSign, hn, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  change A.ord.char B.ord f.pointEquiv * A.ord.weight (fun i => (A.normalSign i * B.normalSign
    (f.pointEquiv i)) * f.weight i) = _
  rw [A.ord.weight_mul, A.ord.weight_mul, A.ord.weight_reindex B.ord f.pointEquiv, ht, Order.det,
    normalSignProduct, normalSignProduct]
  ac_rfl

theorem det_flipBar (f : Signed A.pt B.pt) :
    A.ord.det B.ord (flipBar (A := A) (B := B) f) = A.ketSign * B.ketSign * A.ord.det B.ord f := by
  have hp : A.paritySign = B.paritySign := congrArg parity (A.ord.size_eq B.ord f.pointEquiv)
  have hu : A.ketSign * B.ketSign = (A.gaugeSignProduct * B.gaugeSignProduct) * (A.dualSign * B.dualSign) := by
    rw [ketSign, ketSign, hp, mul_mul_mul_comm, mul_mul_mul_comm B.paritySign A.dualSign,
      Int.units_mul_self, one_mul, mul_comm]
  let w : A.pt → ℤˣ := fun i => (A.normalSign i * B.normalSign (f.pointEquiv i)) * f.weight i
  change A.ord.char B.ord f.pointEquiv * A.ord.weight (fun i => (A.gaugeSign i * B.gaugeSign (f.pointEquiv
    i)) * w i) = _
  rw [A.ord.weight_mul, A.ord.weight_mul, A.ord.weight_reindex B.ord f.pointEquiv, hu,
    mul_assoc (A.gaugeSignProduct * B.gaugeSignProduct), ← A.det_flipDual B f, gaugeSignProduct,
      gaugeSignProduct]
  change _ = _ * (A.ord.char B.ord f.pointEquiv * A.ord.weight w)
  ac_rfl

@[simp] theorem det_rho : A.ord.det A.ord (rho A) = A.gaugeSignProduct := by
  change A.ord.char A.ord (Equiv.refl A.pt) * A.gaugeSignProduct = A.gaugeSignProduct
  rw [Order.char_refl, one_mul]

end Wormholes.SignModel.SignedPoints

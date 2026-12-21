module

public import Wormholes.SignWeight
public import Wormholes.SignOrderLaws
public import Wormholes.SignCarrier

/-!
# The determinant character of a signed finite equivalence

The character multiplies the sign of the underlying permutation by all
fiber signs. It preserves composition and disjoint sum, while the global
twist has sign determined by the number of carrier elements.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.Order

variable {α β γ δ : Type*}

/-- The permutation character times the product of all fiber signs. -/
def det (a : Order α) (b : Order β) (f : Signed α β) : ℤˣ :=
  a.char b f.pointEquiv * a.weight f.weight

@[simp] theorem det_ident (a : Order α) : a.det a (Signed.ident α) = 1 := by
  simp [det, Signed.ident]

/-- The determinant is a character for signed composition. -/
theorem det_comp (a : Order α) (b : Order β) (c : Order γ)
    (g : Signed β γ) (f : Signed α β) :
    a.det c (Signed.comp g f) = b.det c g * a.det b f := by
  change a.char c (f.pointEquiv.trans g.pointEquiv) * a.weight (fun x => g.weight (f.pointEquiv x) * f.weight
    x) =
    (b.char c g.pointEquiv * b.weight g.weight) * (a.char b f.pointEquiv * a.weight f.weight)
  rw [a.char_trans b c, a.weight_mul, a.weight_reindex b f.pointEquiv]
  ac_rfl

/-- The determinant of a disjoint pair is the product of the determinants. -/
theorem det_pair (a : Order α) (b : Order β) (c : Order γ) (d : Order δ)
    (f : Signed α β) (g : Signed γ δ) :
    (a.sum c).det (b.sum d) (Signed.pair f g) = a.det b f * c.det d g := by
  change (a.sum c).char (b.sum d) (Equiv.sumCongr f.pointEquiv g.pointEquiv) *
      (a.sum c).weight (Sum.elim f.weight g.weight) =
    (a.char b f.pointEquiv * a.weight f.weight) * (c.char d g.pointEquiv * c.weight g.weight)
  rw [a.char_sumCongr b c d, a.weight_sum c]
  ac_rfl

@[simp] theorem det_withPositiveSigns (a : Order α) (b : Order β) (e : α ≃ β) :
    a.det b (Signed.withPositiveSigns e) = a.char b e := by
  simp [det, Signed.withPositiveSigns]

@[simp] theorem det_twist (a : Order α) :
    a.det a (Signed.twist α) = (-1 : ℤˣ) ^ a.pointCount := by
  simp [det, Signed.twist]

end Wormholes.SignModel.Order

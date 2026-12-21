module

public import Wormholes.PinCircles

/-!
# The sign of the partition function of any closed multiset is a sign
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace Circles

theorem partitionSign_sq (c : Circles) : c.partitionSign ^ 2 = 1 := by
  change (((Multiplicative.toAdd c : Multiset ℤˣ).map
    (fun s : ℤˣ => -(s : ℤ))).prod) ^ 2 = 1
  induction (Multiplicative.toAdd c : Multiset ℤˣ) using Multiset.induction_on with
  | empty => simp
  | @cons s m ih =>
    have hs : (s : ℤ) ^ 2 = 1 := by
      rw [pow_two, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih, neg_sq, hs, one_mul]

theorem partitionSign_self (c : Circles) : c.partitionSign * c.partitionSign = 1 :=
  (pow_two c.partitionSign).symm.trans c.partitionSign_sq

end Circles

end Wormholes.PinPair

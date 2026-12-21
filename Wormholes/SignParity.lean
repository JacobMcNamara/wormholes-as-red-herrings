module

public import Mathlib

/-!
# Block parity, the crossing sign, and reversing the order of the points
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

def parity (n : ℕ) : ℤˣ := (-1) ^ n

def crossing (m n : ℕ) : ℤˣ := parity (m*n)

def reversal (n : ℕ) : ℤˣ := parity (n.choose 2)

@[simp] theorem parity_zero : parity 0 = 1 := by simp [parity]
@[simp] theorem parity_one : parity 1 = -1 := by simp [parity]
@[simp] theorem parity_add (n m : ℕ) : parity (n+m) = parity n * parity m := pow_add _ _ _

theorem crossing_comm (n m : ℕ) : crossing n m = crossing m n := by
  rw [crossing, crossing, Nat.mul_comm]

theorem crossing_eq {n m k l : ℕ} (h : parity n = parity k) (g : parity m = parity l) :
    crossing n m = crossing k l := by
  unfold crossing parity at *
  rw [pow_mul, h, ← pow_mul, Nat.mul_comm k m, pow_mul, g, ← pow_mul, Nat.mul_comm l k]

theorem crossing_add (n m k : ℕ) :
    crossing n (m+k) = crossing n m * crossing n k := by
  rw [crossing, Nat.mul_add, parity_add]
  rfl

@[simp] theorem crossing_zero (n : ℕ) : crossing n 0 = 1 := by simp [crossing]
@[simp] theorem crossing_one (n : ℕ) : crossing n 1 = parity n := by simp [crossing]

@[simp] theorem crossing_diag (n : ℕ) : crossing n n = parity n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [crossing_add, crossing_comm _ n, crossing_add, ih, crossing_one, Int.units_mul_self,
      one_mul, crossing_one]

theorem reversal_succ (n : ℕ) : reversal (n+1) = parity n * reversal n := by
  unfold reversal
  rw [Nat.choose_succ_succ, Nat.choose_one_right, parity_add]

@[simp] theorem reversal_zero : reversal 0 = 1 := by simp [reversal]

theorem reversal_add (n m : ℕ) :
    reversal (n+m) = crossing n m * reversal n * reversal m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, reversal_succ, ih, crossing_add, parity_add, crossing_one,
      reversal_succ]
    ac_rfl

theorem cancel_twice (x y : ℤˣ) : x * (x * y) = y := by
  rw [← mul_assoc, Int.units_mul_self, one_mul]

end Wormholes.SignModel

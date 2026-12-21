module

public import Wormholes.PinPointBase
public import Wormholes.PinPairPhase

/-!
# Pin transport in an outward interval and sign reversal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open PinPoint
open scoped ComplexConjugate

/-- A frame change from the common positive normal to the chosen normal. -/
def axis (A : Point) : ℂ := if A.negativeNormal then Complex.I else 1

@[simp] theorem axis_sq (A : Point) : axis A ^ 2 = normal A := by
  simp only [axis, normal, sign]
  cases A.negativeNormal <;> simp

@[simp] theorem axis_ne (A : Point) : axis A ≠ 0 := by
  unfold axis
  split <;> simp

/-- Restore the normal frame changes on either end of an interval. -/
def liftSign (A B : Point) (s : ℤˣ) : ℂ :=
  axis B * Complex.I * (s : ℤ) / axis A

theorem liftSign_sq (A B : Point) (s : ℤˣ) :
    liftSign A B s ^ 2 = -(normal A * normal B) := by
  have hs : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [liftSign, div_pow, mul_pow, mul_pow, axis_sq, Complex.I_sq, hs, axis_sq]
  have ha : normal A ≠ 0 := by rw [← axis_sq]; exact pow_ne_zero _ (axis_ne _)
  apply (div_eq_iff ha).mpr
  calc
    _ = -(normal A ^ 2 * normal B) := by rw [normal_sq]; ring
    _ = _ := by ring

theorem liftSign_reverse (A B : Point) (s : ℤˣ) :
    liftSign B A (-s) * liftSign A B s = 1 := by
  have hs : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  simp only [liftSign, Units.val_neg, Int.cast_neg]
  field_simp
  linear_combination -Complex.I ^ 2 * hs - Complex.I_sq

/-- Both possible lifts of the transport occur, for every pair of normals. -/
theorem liftSign_surjective {A B : Point} (t : Interval A B) :
    ∃ s : ℤˣ, liftSign A B s = t.label := by
  have h : (liftSign A B 1) ^ 2 = t.label ^ 2 :=
    (liftSign_sq _ _ _).trans t.sq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1,h⟩
  · refine ⟨-1,?_⟩
    rw [show liftSign A B (-1) = -liftSign A B 1 by simp [liftSign, neg_div], h, neg_neg]

/-- The two interval transports in one step of an alternating loop.
The second has been reflected, changing its sign. -/
theorem liftSign_step (A B C : Point) (s t : ℤˣ) :
    liftSign A B s * (-liftSign B C t) =
      axis C / axis A * (((s*t : ℤˣ) : ℤ) : ℂ) := by
  simp only [liftSign, Units.val_mul, Int.cast_mul]
  field_simp
  linear_combination -Complex.I_sq

end Wormholes.PinPair

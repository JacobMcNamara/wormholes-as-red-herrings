module

public import Wormholes.PinTransport

/-!
# Interval labels with incoming and outgoing endpoints

The value `true` indicates an incoming endpoint. Multiplication by `I`
reverses its normal to give the outward normal, so a directed interval always has the same outward
transport formula. The two signs give exactly the two possible lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
open scoped ComplexConjugate

def axisAt (A : Point) (e : Bool) : ℂ :=
  (if e then Complex.I else 1) * axis A

def edgeNormal (A : Point) (e : Bool) : ℂ := if e then -normal A else normal A

@[simp] theorem axisAt_false (A : Point) : axisAt A false = axis A := by simp [axisAt]
@[simp] theorem axisAt_true (A : Point) : axisAt A true = Complex.I * axis A := rfl

@[simp] theorem axisAt_sq (A : Point) (e : Bool) : axisAt A e ^ 2 = edgeNormal A e := by
  cases e <;> simp [axisAt, edgeNormal, mul_pow]

@[simp] theorem axisAt_ne (A : Point) (e : Bool) : axisAt A e ≠ 0 := by
  cases e <;> simp [axisAt]

@[simp] theorem edgeNormal_sq (A : Point) (e : Bool) : edgeNormal A e ^ 2 = 1 := by
  cases e <;> simp [edgeNormal]

@[simp] theorem edgeNormal_ne (A : Point) (e : Bool) : edgeNormal A e ≠ 0 := by
  rw [← axisAt_sq]
  exact pow_ne_zero _ (axisAt_ne _ _)

theorem unit_cast_sq (s : ℤˣ) : (((s : ℤ) : ℂ)) ^ 2 = 1 := by
  rw [pow_two, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

def edgeLabel (A B : Point) (e f : Bool) (s : ℤˣ) : ℂ :=
  axisAt B f * Complex.I * (s : ℤ) / axisAt A e

@[simp] theorem edgeLabel_out (A B : Point) (s : ℤˣ) :
    edgeLabel A B false false s = liftSign A B s := by simp [edgeLabel, liftSign]

@[simp] theorem edgeLabel_neg (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel A B e f (-s) = -edgeLabel A B e f s := by
  simp [edgeLabel, neg_div]

theorem edgeLabel_sq (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel A B e f s ^ 2 = -(edgeNormal A e * edgeNormal B f) := by
  rw [edgeLabel, div_pow, mul_pow, mul_pow, axisAt_sq, Complex.I_sq, unit_cast_sq,
    axisAt_sq]
  apply (div_eq_iff (edgeNormal_ne A e)).mpr
  calc
    _ = -(edgeNormal A e ^ 2 * edgeNormal B f) := by rw [edgeNormal_sq]; ring
    _ = _ := by ring

theorem edgeLabel_fourth (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel A B e f s ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, edgeLabel_sq, neg_sq, mul_pow,
    edgeNormal_sq, edgeNormal_sq, one_mul]

@[simp] theorem edgeLabel_norm (A B : Point) (e f : Bool) (s : ℤˣ) :
    ‖edgeLabel A B e f s‖ = 1 := norm_of_fourth (edgeLabel_fourth A B e f s)

theorem edgeLabel_reverse (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel B A f e (-s) * edgeLabel A B e f s = 1 := by
  simp only [edgeLabel, Units.val_neg, Int.cast_neg]
  field_simp
  linear_combination -Complex.I ^ 2 * unit_cast_sq s - Complex.I_sq

theorem edgeLabel_reverse_inv (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel B A f e (-s) = (edgeLabel A B e f s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (edgeLabel_reverse A B e f s)

theorem edgeLabel_reverse_conj (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel B A f e (-s) = conj (edgeLabel A B e f s) :=
  (edgeLabel_reverse_inv A B e f s).trans (inv_of_fourth (edgeLabel_fourth A B e f s))

theorem edgeLabel_surjective {A B : Point} {e f : Bool} (z : ℂ)
    (hz : z ^ 2 = -(edgeNormal A e * edgeNormal B f)) :
    ∃ s : ℤˣ, edgeLabel A B e f s = z := by
  have he : (edgeLabel A B e f 1) ^ 2 = z ^ 2 := (edgeLabel_sq _ _ _ _ _).trans hz.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact ⟨1, he⟩
  · exact ⟨-1, by rw [edgeLabel_neg, he, neg_neg]⟩

theorem edgeLabel_injective (A B : Point) (e f : Bool) :
    Function.Injective (edgeLabel A B e f) := by
  intro s t h
  have hst : ((s : ℤ) : ℂ) = ((t : ℤ) : ℂ) := by
    unfold edgeLabel at h
    exact mul_left_cancel₀ (mul_ne_zero (axisAt_ne B f) Complex.I_ne_zero)
      ((div_left_inj₀ (axisAt_ne A e)).mp h)
  exact Units.ext (Int.cast_injective hst)

theorem edgeLabel_range (A B : Point) (e f : Bool) :
    Set.range (edgeLabel A B e f) = {z : ℂ | z ^ 2 = -(edgeNormal A e * edgeNormal B f)} := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact edgeLabel_sq _ _ _ _ _
  · exact edgeLabel_surjective z

theorem edgeLabel_two (A B : Point) (e f : Bool) (z : ℂ) :
    z ^ 2 = -(edgeNormal A e * edgeNormal B f) ↔
      z = edgeLabel A B e f 1 ∨ z = -edgeLabel A B e f 1 := by
  rw [← edgeLabel_sq A B e f 1, sq_eq_sq_iff_eq_or_eq_neg]

@[simp] theorem edgeLabel_input_output (A : Point) (s : ℤˣ) :
    edgeLabel A A true false s = (s : ℤ) := by
  simp only [edgeLabel, axisAt_false, axisAt_true]
  field_simp

@[simp] theorem edgeLabel_output_input (A : Point) (s : ℤˣ) :
    edgeLabel A A false true s = -(s : ℤ) := by
  simp only [edgeLabel, axisAt_false, axisAt_true]
  field_simp
  linear_combination Complex.I_sq

@[simp] theorem edgeLabel_ident (A : Point) : edgeLabel A A true false 1 = 1 := by simp

end Wormholes.PinPair

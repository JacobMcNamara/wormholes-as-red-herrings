module

public import Wormholes.StabilizedEdge

/-!
# Gluing directed interval labels

An outgoing endpoint sewn to an incoming endpoint concatenates the
edge signs. Reversing the direction of the seam negates that sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint

theorem edgeLabel_glue (A B C : Point) (e g : Bool) (s t : ℤˣ) :
    edgeLabel B C true g t * edgeLabel A B e false s =
      edgeLabel A C e g (s * t) := by
  simp only [edgeLabel, axisAt_true, axisAt_false, Units.val_mul, Int.cast_mul]
  field_simp

theorem edgeLabel_source_input (A B : Point) (f : Bool) (s : ℤˣ) :
    Complex.I * edgeLabel A B true f s = edgeLabel A B false f s := by
  simp only [edgeLabel, axisAt_true, axisAt_false]
  field_simp

theorem edgeLabel_target_input (A B : Point) (e : Bool) (s : ℤˣ) :
    edgeLabel A B e true s = Complex.I * edgeLabel A B e false s := by
  simp only [edgeLabel, axisAt_true, axisAt_false]
  ring

theorem edgeLabel_glue_opposite (A B C : Point) (e g : Bool) (s t : ℤˣ) :
    edgeLabel B C false g t * edgeLabel A B e true s =
      edgeLabel A C e g (-(s * t)) := by
  rw [← edgeLabel_source_input B C g t, edgeLabel_target_input A B e s, edgeLabel_neg]
  calc
    _ = Complex.I ^ 2 * (edgeLabel B C true g t * edgeLabel A B e false s) := by ring
    _ = _ := by rw [Complex.I_sq, edgeLabel_glue, neg_one_mul]

theorem edgeLabel_glue_three (A B C D : Point) (e h : Bool) (s t u : ℤˣ) :
    edgeLabel C D true h u * edgeLabel B C true false t * edgeLabel A B e false s =
      edgeLabel A D e h (s * t * u) := by
  rw [edgeLabel_glue, edgeLabel_glue, mul_assoc]

theorem edgeLabel_circle (A : Point) (s c : ℤˣ) :
    (c : ℤ) * edgeLabel A A true false s = ((c * s : ℤˣ) : ℤ) := by
  simp [Units.val_mul]

theorem edgeLabel_circle_opposite (A : Point) (s c : ℤˣ) :
    (c : ℤ) * edgeLabel A A false true s = ((-(c * s) : ℤˣ) : ℤ) := by
  simp [Units.val_mul]

end Wormholes.PinPair

module

public import Wormholes.StabilizedEdgeGlue
public import Wormholes.StabilizedLabel

/-!
# Signed changes of interval endpoints and sewing frames
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
open scoped ComplexConjugate

theorem signedIso_label_axisAt (A B : Point) (e : Bool) (s : ℤˣ) :
    (signedIso A B s).label = axisAt B e * (s : ℤ) / axisAt A e := by
  rw [signedIso_label]
  cases e
  · simp
  · simp only [axisAt_true]
    field_simp

theorem edgeLabel_relabel_mul (A A' B B' : Point) (e f : Bool) (u v s : ℤˣ) :
    edgeLabel A' B' e f (u * v * s) * (signedIso A A' u).label =
      (signedIso B B' v).label * edgeLabel A B e f s := by
  rw [signedIso_label_axisAt A A' e, signedIso_label_axisAt B B' f]
  simp only [edgeLabel, Units.val_mul, Int.cast_mul]
  field_simp
  linear_combination unit_cast_sq u

theorem edgeLabel_relabel (A A' B B' : Point) (e f : Bool) (u v s : ℤˣ) :
    edgeLabel A' B' e f (u * v * s) =
      (signedIso B B' v).label * edgeLabel A B e f s *
        (PinPoint.inv (signedIso A A' u)).label := by
  have he := congrArg (fun z => z * (PinPoint.inv (signedIso A A' u)).label)
    (edgeLabel_relabel_mul A A' B B' e f u v s)
  rw [mul_assoc (edgeLabel A' B' e f (u * v * s)), inv_label,
    Iso.mul_conj, mul_one] at he
  exact he

theorem edgeLabel_glue_iso (A B C D : Point) (e f : Bool) (s c t : ℤˣ) :
    edgeLabel C D true f t * (signedIso B C c).label * edgeLabel A B e false s =
      edgeLabel A D e f (s * c * t) := by
  simp only [signedIso_label, edgeLabel, axisAt_true, axisAt_false, Units.val_mul,
    Int.cast_mul]
  field_simp

theorem edgeLabel_glue_iso_opposite (A B C D : Point) (e f : Bool) (s c t : ℤˣ) :
    edgeLabel C D false f t * (signedIso B C c).label * edgeLabel A B e true s =
      edgeLabel A D e f (-(s * c * t)) := by
  rw [← edgeLabel_source_input C D f t, edgeLabel_target_input A B e s, edgeLabel_neg]
  calc
    _ = Complex.I ^ 2 *
        (edgeLabel C D true f t * (signedIso B C c).label * edgeLabel A B e false s) := by ring
    _ = _ := by rw [Complex.I_sq, edgeLabel_glue_iso, neg_one_mul]

theorem edgeLabel_circle_iso (A : Point) (s c : ℤˣ) :
    (signedIso A A c).label * edgeLabel A A true false s = ((c * s : ℤˣ) : ℤ) := by
  simpa only [signedIso_label, mul_div_cancel_left₀ _ (axis_ne A)] using
    edgeLabel_circle A s c

end Wormholes.PinPair

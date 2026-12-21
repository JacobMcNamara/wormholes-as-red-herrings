module

public import Wormholes.StabilizedStrandMaps

/-!
# Sewing and closing two-axis strand transports
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable

theorem strand_glue_iso (A B C D : Point) (e f : Bool) (s c t : ℤˣ) :
    strand C D true f t * realize (signedIso B C c) * strand A B e false s =
      strand A D e f (s * c * t) := by
  rw [strand, strand, strand, realize, ← frameElement_comp, ← frameElement_comp]
  apply congrArg (frameElement A D)
  apply lift_injective
  rw [lift_add, lift_add, lift_edgeIndex, lift_index, lift_edgeIndex, lift_edgeIndex,
    edgeLabel_glue_iso]

theorem strand_glue_iso_opposite (A B C D : Point) (e f : Bool) (s c t : ℤˣ) :
    strand C D false f t * realize (signedIso B C c) * strand A B e true s =
      strand A D e f (-(s * c * t)) := by
  rw [strand, strand, strand, realize, ← frameElement_comp, ← frameElement_comp]
  apply congrArg (frameElement A D)
  apply lift_injective
  rw [lift_add, lift_add, lift_edgeIndex, lift_index, lift_edgeIndex, lift_edgeIndex,
    edgeLabel_glue_iso_opposite]

theorem strand_circle_iso (A : Point) (s c : ℤˣ) :
    realize (signedIso A A c) * strand A A true false s =
      realize (signedIso A A (c * s)) := by
  rw [strand_input_output, ← realize_comp, signedIso_comp]

theorem strand_circle_iso_opposite (A : Point) (s c : ℤˣ) :
    realize (signedIso A A c) * strand A A false true s =
      realize (signedIso A A (-(c * s))) := by
  rw [strand_output_input, ← realize_comp, signedIso_comp, mul_neg]

theorem strand_circle_one (A : Point) (s c : ℤˣ) (h : c * s = 1) :
    realize (signedIso A A c) * strand A A true false s = 1 := by
  rw [strand_circle_iso, h, signedIso_one, realize_ident]

theorem strand_circle_deck (A : Point) (s c : ℤˣ) (h : c * s = -1) :
    realize (signedIso A A c) * strand A A true false s = deck := by
  rw [strand_circle_iso, h, signedIso_twist, realize_twist]

end Wormholes.PinPair.Stable

module

public import Wormholes.StabilizedJoins
public import Wormholes.StabilizedEdgeDuality

/-!
# Changes of frame at the endpoints of an interval

The equalities of complex coefficients lift uniquely to equalities of
quaternions in the indicated endpoint frames.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped ComplexConjugate

theorem strand_of_lift (A B : Point) (e f : Bool) (s : ℤˣ) (k : ZMod 4)
    (hk : lift k = edgeLabel A B e f s) : strand A B e f s = frameElement A B k := by
  apply congrArg (frameElement A B)
  exact lift_injective ((lift_edgeIndex A B e f s).trans hk.symm)

theorem strand_relabel (A A' B B' : Point) (e f : Bool) (u v s : ℤˣ) :
    strand A' B' e f (u * v * s) =
      realize (signedIso B B' v) * strand A B e f s *
        (realize (signedIso A A' u))⁻¹ := by
  simp only [strand, realize, ← frameElement_inv, ← frameElement_comp]
  apply congrArg (frameElement A' B')
  apply lift_injective
  rw [lift_edgeIndex, lift_add, lift_add, lift_neg, lift_index, lift_index, lift_edgeIndex]
  exact edgeLabel_relabel A A' B B' e f u v s

theorem strand_relabel_mul (A A' B B' : Point) (e f : Bool) (u v s : ℤˣ) :
    strand A' B' e f (u * v * s) * realize (signedIso A A' u) =
      realize (signedIso B B' v) * strand A B e f s := by
  rw [strand_relabel, inv_mul_cancel_right]

theorem strand_dual (A B : Point) (e f : Bool) (s : ℤˣ) :
    strand (dual A) (dual B) (!e) (!f)
      (edgeDualSign A e * edgeDualSign B f * s) = strand A B e f s := by
  rw [strand, strand, frameElement_dual]
  apply congrArg (frameElement A B)
  apply lift_injective
  rw [lift_edgeIndex, lift_edgeIndex, edgeLabel_dual]

theorem strand_conjugate (A B : Point) (e f : Bool) (s : ℤˣ) :
    strand (bar A) (bar B) e f (-(edgeConjugationSign A e * edgeConjugationSign B f * s)) =
      strand A B e f s := by
  rw [strand, strand, ← frameElement_bar A B]
  apply congrArg (frameElement (bar A) (bar B))
  apply lift_injective
  rw [lift_edgeIndex, sub_eq_add_neg, lift_add, lift_add, lift_neg,
    lift_gaugeIndex, lift_gaugeIndex, lift_edgeIndex, edgeLabel_conjugate]

theorem strand_ketBordism_source (A B : Point) (f : Bool) (s : ℤˣ) :
    strand (bar A) B false f (-(xFlag A * dFlag A) * s) =
      strand A B true f s * (realize (rho A))⁻¹ := by
  rw [strand, strand, realize, ← frameElement_inv, ← frameElement_comp]
  apply congrArg (frameElement (bar A) B)
  apply lift_injective
  rw [lift_edgeIndex, lift_add, lift_neg, lift_index, lift_edgeIndex]
  simpa only [inv_of_fourth (rho A).fourth] using edgeLabel_ketBordism_source A B f s

theorem strand_ketBordism_target (A B : Point) (e : Bool) (s : ℤˣ) :
    strand A (bar B) e false (-(xFlag B * dFlag B) * s) =
      realize (rho B) * strand A B e true s := by
  rw [strand, strand, realize, ← frameElement_comp]
  apply congrArg (frameElement A (bar B))
  apply lift_injective
  rw [lift_edgeIndex, lift_add, lift_index, lift_edgeIndex, edgeLabel_ketBordism_target]

@[simp] theorem strand_input_output (A : Point) (s : ℤˣ) :
    strand A A true false s = realize (signedIso A A s) := by
  rw [strand, realize]
  apply congrArg (frameElement A A)
  apply lift_injective
  simp [lift_edgeIndex]

theorem strand_output_input (A : Point) (s : ℤˣ) :
    strand A A false true s = realize (signedIso A A (-s)) := by
  rw [strand, realize]
  apply congrArg (frameElement A A)
  apply lift_injective
  simp [lift_edgeIndex, neg_div]

end Wormholes.PinPair.Stable

module

public import Wormholes.StabilizedStrand
public import Wormholes.StabilizedEdgeGlue

/-!
# Frame composition at an interval seam and closure around a circle
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped Classical

variable (A B C : Point) (e g : Bool) (s t : ℤˣ)

theorem strand_glue :
    strand B C true g t * strand A B e false s = strand A C e g (s * t) := by
  rw [strand,strand,strand,← frameElement_comp]
  apply congrArg (frameElement A C)
  apply lift_injective
  rw [lift_add,lift_edgeIndex,lift_edgeIndex,lift_edgeIndex,edgeLabel_glue]

theorem strand_glue_opposite :
    strand B C false g t * strand A B e true s = strand A C e g (-(s * t)) := by
  rw [strand,strand,strand,← frameElement_comp]
  apply congrArg (frameElement A C)
  apply lift_injective
  rw [lift_add,lift_edgeIndex,lift_edgeIndex,lift_edgeIndex,edgeLabel_glue_opposite]

theorem strand_ident : strand A A true false 1 = 1 := by
  have h : edgeIndex A A true false 1 = 0 :=
    lift_injective (by rw [lift_edgeIndex,edgeLabel_ident,lift_zero])
  rw [strand,h,frameElement_zero]

/-- The two elements of the kernel of the map to the ordinary frames. -/
def central (u : ℤˣ) : FrameLifts := if u = 1 then 1 else deck

@[simp] theorem central_one : central 1 = 1 := by simp [central]
@[simp] theorem central_neg_one : central (-1) = deck := by decide

theorem central_mul (u v : ℤˣ) : central (u * v) = central u * central v := by
  obtain rfl|rfl := Int.units_eq_one_or u <;>
    obtain rfl|rfl := Int.units_eq_one_or v <;> simp [deck_sq]

theorem central_comm (u : ℤˣ) (q : FrameLifts) : central u * q = q * central u := by
  obtain rfl|rfl := Int.units_eq_one_or u <;> simp [deck_comm q]

theorem central_injective : Function.Injective central := by
  intro u v
  obtain rfl|rfl := Int.units_eq_one_or u <;>
    obtain rfl|rfl := Int.units_eq_one_or v <;> decide

theorem strand_circle : strand A A true false s = central s := by
  obtain rfl|rfl := Int.units_eq_one_or s
  · rw [strand_ident,central_one]
  · rw [strand_neg,strand_ident,one_mul,central_neg_one]

theorem strand_twist : strand A B e g (s*t) = strand A B e g s * central t := by
  obtain rfl|rfl := Int.units_eq_one_or t <;> simp [strand_neg]

theorem strand_sew (c : ℤˣ) :
    strand B C true g t * central c * strand A B e false s =
      strand A C e g (s * c * t) := by
  rw [mul_assoc,central_comm c,← mul_assoc,strand_glue,mul_right_comm s c,← strand_twist]

end Wormholes.PinPair.Stable

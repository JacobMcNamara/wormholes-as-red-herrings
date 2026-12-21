module

public import Wormholes.SplitPinExtension
public import Wormholes.StabilizedLabel

/-! # Sign labels in split Pin⁻ frames

The normal and auxiliary flags choose a frame in the split extension.
These are coordinates for the split model, whose auxiliary reversal has
order two; they do not identify that reversal with the quaternion lift.
-/

@[expose] public noncomputable section

namespace Wormholes.SplitPinExtension

/-- The split frame with its auxiliary reversal on the left. -/
def frame (A : PinPoint.Point) : Split :=
  (if A.negativeGauge then reversal else 1) * (if A.negativeNormal then incl normal else 1)

/-- A relative sign expressed in the two chosen split frames. -/
def label (A B : PinPoint.Point) (s : ℤˣ) : Split :=
  frame B * (if s = 1 then 1 else incl deckH) * (frame A)⁻¹

/-- Normal conjugation changes the sign coordinate by the two normal flags. -/
theorem label_bar (A B : PinPoint.Point) (s : ℤˣ) :
    label (PinPoint.bar A) (PinPoint.bar B) ((PinPair.dFlag A * PinPair.dFlag B) * s) =
      label A B s := by
  rcases A with ⟨ax, ad⟩
  rcases B with ⟨bx, bd⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> revert ax ad bx bd <;> decide

theorem label_dual (A B : PinPoint.Point) (s : ℤˣ) :
    label (PinPoint.dual A) (PinPoint.dual B) ((PinPair.dFlag A * PinPair.dFlag B) * s) =
      label A B s := by
  rcases A with ⟨ax, ad⟩
  rcases B with ⟨bx, bd⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> revert ax ad bx bd <;> decide

theorem label_reflect (A : PinPoint.Point) : label (PinPoint.bar A) A 1 = reversal := by
  rcases A with ⟨ax, ad⟩
  revert ax ad
  decide

theorem label_twist (A : PinPoint.Point) : label A A (-1) = incl deckH := by
  rcases A with ⟨ax, ad⟩
  revert ax ad
  decide

@[simp] theorem label_identity (A : PinPoint.Point) : label A A 1 = 1 := by
  simp [label]

theorem label_comp (A B C : PinPoint.Point) (t s : ℤˣ) :
    label A C (t * s) = label B C t * label A B s := by
  have hz : (if t * s = 1 then (1 : Split) else incl deckH) =
      (if t = 1 then 1 else incl deckH) * (if s = 1 then 1 else incl deckH) := by
    rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  unfold label
  rw [hz]
  group

theorem splitProject_label (A B : PinPoint.Point) (s : ℤˣ) :
    splitProject (label A B s) = (A.negativeNormal ^^ B.negativeNormal, A.negativeGauge ^^ B.negativeGauge) := by
  rcases A with ⟨ax, ad⟩
  rcases B with ⟨bx, bd⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> revert ax ad bx bd <;> decide

end Wormholes.SplitPinExtension

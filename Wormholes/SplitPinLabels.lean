module

public import Wormholes.SplitPinCoordinates

/-! # Unique sign coordinates for split labels with prescribed flags -/

@[expose] public noncomputable section

namespace Wormholes.SplitPinExtension

theorem label_injective (A B : PinPoint.Point) : Function.Injective (label A B) := by
  rcases A with ⟨ax, ad⟩
  rcases B with ⟨bx, bd⟩
  intro s t
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;>
    revert ax ad bx bd <;> decide

/-- Every split element with the required flags is one of the two sign labels. -/
theorem label_cases (A B : PinPoint.Point) (q : Split)
    (hq : splitProject q = (A.negativeNormal ^^ B.negativeNormal, A.negativeGauge ^^ B.negativeGauge)) :
    label A B 1 = q ∨ label A B (-1) = q := by
  rcases A with ⟨ax, ad⟩
  rcases B with ⟨bx, bd⟩
  rcases q with ⟨ql, qr⟩
  obtain ⟨k, hk⟩ := exists_a ql
  have hl : ql = (⟨QuaternionGroup.a k, rfl⟩ : AxisStabilizer) := Subtype.ext hk
  subst ql
  clear hk
  rcases Int.units_eq_one_or qr with rfl | rfl <;>
    revert ax ad bx bd k <;> decide

/-- The flags characterize precisely those elements having a unique sign coordinate. -/
theorem label_iff (A B : PinPoint.Point) (q : Split) :
    (∃! s : ℤˣ, label A B s = q) ↔
      splitProject q = (A.negativeNormal ^^ B.negativeNormal, A.negativeGauge ^^ B.negativeGauge) := by
  constructor
  · rintro ⟨s, rfl, _⟩
    exact splitProject_label A B s
  · intro hq
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, label A B s = q := by
      rcases label_cases A B q hq with h | h
      · exact ⟨1, h⟩
      · exact ⟨-1, h⟩
    exact ⟨s, hs, fun t ht ↦ label_injective A B (ht.trans hs.symm)⟩

/-- The two signs parametrize the split elements with the prescribed endpoint flags. -/
def labelEquiv (A B : PinPoint.Point) :
    ℤˣ ≃ {q : Split // splitProject q = (A.negativeNormal ^^ B.negativeNormal,
      A.negativeGauge ^^ B.negativeGauge)} :=
  Equiv.ofBijective (fun s ↦ ⟨label A B s, splitProject_label A B s⟩) ⟨
    fun _ _ h ↦ label_injective A B (congrArg Subtype.val h),
    fun q ↦ by
      obtain ⟨s, hs, _⟩ := (label_iff A B q.val).mpr q.property
      exact ⟨s, Subtype.ext hs⟩⟩

@[simp] theorem labelEquiv_val (A B : PinPoint.Point) (s : ℤˣ) :
    (labelEquiv A B s).val = label A B s := rfl

@[simp] theorem labelEquiv_symm_label (A B : PinPoint.Point) (s : ℤˣ) :
    (labelEquiv A B).symm ⟨label A B s, splitProject_label A B s⟩ = s :=
  (labelEquiv A B).symm_apply_apply s

end Wormholes.SplitPinExtension

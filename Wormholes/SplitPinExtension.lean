module

public import Wormholes.SplitPinExtensionSplit
public import Wormholes.SplitPinExtensionCompare

/-! # The split Pin⁻ reversal and its nonsplit quaternion implementation

In the dimension-one checked model, `H` is the normal-axis Pin⁻
subgroup. The grading automorphism fixes its Spin sector and multiplies
orientation-reversing elements by `deckH`. `Split` is the semidirect product
of that subgroup with the two-element sign group, as in the algebraic
Pin⁻ splitting of Freed--Hopkins (3.34). Mathlib writes the normal
factor first, `H ⋊[action] ℤˣ`.

The new split generator has square one. Conjugation by the quaternion
auxiliary lift implements the same automorphism, but that lift and the
combined two-axis quaternion reflection square to `deck`. No group
homomorphism preserving these axis flags can identify the two extensions.
These statements concern the finite algebraic model; they do not identify
geometric 𝒯̂ data or change the conventions of a bordism source.
-/

@[expose] public noncomputable section

namespace Wormholes.SplitPinExtension

open PinPoint.Stable

/-- Axis flags for the split extension, in normal and new-reversal order. -/
def splitProject (x : Split) : Bool × Bool :=
  (orientation x.left, decide (x.right = -1))

theorem orientation_action (s : ℤˣ) (h : AxisStabilizer) : orientation (action s h) = orientation h := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [orientation_alpha]

theorem splitProject_mul (x y : Split) : splitProject (x * y) =
    ((splitProject x).1 ^^ (splitProject y).1,
      (splitProject x).2 ^^ (splitProject y).2) := by
  apply Prod.ext
  · exact (orientation_mul x.left (action x.right y.left)).trans
      (congrArg (fun z => orientation x.left ^^ z) (orientation_action x.right y.left))
  · change decide (x.right * y.right = -1) =
      (decide (x.right = -1) ^^ decide (y.right = -1))
    rcases Int.units_eq_one_or x.right with hx | hx <;>
      rcases Int.units_eq_one_or y.right with hy | hy <;> rw [hx, hy] <;> decide

@[simp] theorem splitProject_reversal : splitProject reversal = (false, true) := by decide

@[simp] theorem splitProject_normal : splitProject (incl normal) = (true, false) := by decide

theorem splitProject_combined : splitProject (reversal * incl normal) = (true, true) := by
  rw [splitProject_mul, splitProject_reversal, splitProject_normal]
  rfl

/-- Both algebraic models record the same two changed axes for the combined reflection. -/
theorem combined_same_flags : splitProject (reversal * incl normal) = project (auxiliaryLift * tangentLift) := by
  rw [splitProject_combined, quaternion_combined_project]

/-- Matching conjugation actions does not match the square of the implementing element. -/
theorem squares_differ : reversal ^ 2 = 1 ∧ auxiliaryLift ^ 2 = deck ∧ deck ≠ 1 :=
  ⟨reversal_pow_two, by simpa only [pow_two] using auxiliaryLift_sq, deck_ne_one⟩

theorem combined_squares_differ :
    (reversal * incl normal) ^ 2 = 1 ∧ (auxiliaryLift * tangentLift) ^ 2 = deck ∧ deck ≠ 1 :=
  ⟨reversal_normal_sq, quaternion_combined_sq, deck_ne_one⟩

/-- An order-two split reversal cannot map to any auxiliary-reversing quaternion lift. -/
theorem no_auxiliary_reversal (f : Split →* FrameLifts) (hf : (project (f reversal)).2 = true) : False := by
  have hs : f reversal * f reversal = 1 := by
    rw [← map_mul, reversal_sq, map_one]
  have hn : project (f reversal) ≠ (false, false) := by
    intro he
    have hh := congrArg Prod.snd he
    rw [hf] at hh
    contradiction
  exact deck_ne_one ((square_of_reversal (f reversal) hn).symm.trans hs)

theorem no_quaternion_hom : ¬ ∃ f : Split →* FrameLifts, f reversal = auxiliaryLift := by
  rintro ⟨f, hf⟩
  exact no_auxiliary_reversal f (by rw [hf]; rfl)

theorem no_flag_preserving_hom :
    ¬ ∃ f : Split →* FrameLifts, ∀ x, project (f x) = splitProject x := by
  rintro ⟨f, hf⟩
  apply no_auxiliary_reversal f
  have he := congrArg Prod.snd (hf reversal)
  simpa only [splitProject_reversal] using he

end Wormholes.SplitPinExtension

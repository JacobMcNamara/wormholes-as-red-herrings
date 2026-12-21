module

public import Wormholes.PinPointCover

/-!
# Two chosen axes and their quaternion lifts

The two coordinates record reversals of the tangent axis and of an
auxiliary axis. We use the quaternion group above this diagonal
subgroup of O(2). Reversing the auxiliary direction changes which frame
is used to express a lift, while keeping the underlying element fixed.
-/

@[expose] public section

namespace Wormholes.PinPoint.Stable

abbrev FrameLifts := QuaternionGroup 2

def tangentLift : FrameLifts := .a 1
def auxiliaryLift : FrameLifts := .xa 0
def deck : FrameLifts := .a 2

/-- The frame for the opposite auxiliary direction uses the lift `j`. -/
def aux (x : Bool) : FrameLifts := if x then auxiliaryLift else 1

/-- A pair of flags, in tangent and auxiliary order. -/
def project : FrameLifts → Bool × Bool
  | .a k => (cover k, false)
  | .xa k => (cover k, true)

@[simp] theorem project_one : project 1 = (false, false) := by decide
@[simp] theorem project_tangentLift : project tangentLift = (true, false) := by decide
@[simp] theorem project_auxiliaryLift : project auxiliaryLift = (false, true) := by decide
@[simp] theorem project_deck : project deck = (false, false) := by decide
@[simp] theorem project_aux (x : Bool) : project (aux x) = (false, x) := by
  cases x <;> decide

theorem tangentLift_sq : tangentLift * tangentLift = deck := by decide
theorem auxiliaryLift_sq : auxiliaryLift * auxiliaryLift = deck := by decide
theorem deck_sq : deck * deck = 1 := by decide
theorem deck_ne_one : deck ≠ 1 := by decide
theorem ji : auxiliaryLift * tangentLift = deck * (tangentLift * auxiliaryLift) := by decide

theorem deck_comm (q : FrameLifts) : deck * q = q * deck := by
  cases q with
  | a k | xa k => revert k; decide

theorem project_mul (q r : FrameLifts) :
    project (q * r) = ((project q).1 ^^ (project r).1, (project q).2 ^^ (project r).2) := by
  cases q with
  | a k | xa k =>
    cases r with
    | a l | xa l => revert k l; decide

@[simp] theorem project_inv (q : FrameLifts) : project q⁻¹ = project q := by
  cases q with
  | a k | xa k => revert k; decide

theorem project_surjective : Function.Surjective project := by
  rintro ⟨x, y⟩
  obtain ⟨k, hk⟩ := cover_surjective x
  subst x
  cases y
  · exact ⟨.a k, rfl⟩
  · exact ⟨.xa k, rfl⟩

/-- Every lift is determined up to a single central deck transformation. -/
theorem project_fiber (q r : FrameLifts) :
    project q = project r ↔ q = r ∨ q = r * deck := by
  cases q with
  | a k | xa k =>
    cases r with
    | a l | xa l => revert k l; decide

theorem project_two_distinct (q : FrameLifts) : q ≠ q * deck := by
  intro h
  exact deck_ne_one (mul_left_cancel (h.symm.trans (mul_one q).symm))

/-- The square of every lift reversing at least one of the two marked
axes is the central deck element. -/
theorem square_of_reversal (q : FrameLifts) (h : project q ≠ (false, false)) : q * q = deck := by
  cases q with
  | a k | xa k => revert k; decide

/-- Convert a relative coefficient in the cyclic subgroup into the
action in a common stabilized frame. -/
def frameElement (A B : Point) (k : ZMod 4) : FrameLifts :=
  aux B.negativeGauge * QuaternionGroup.a k * (aux A.negativeGauge)⁻¹

theorem project_frameElement (A B : Point) (k : ZMod 4) :
    project (frameElement A B k) = (cover k, A.negativeGauge ^^ B.negativeGauge) := by
  rw [frameElement, project_mul, project_mul, project_inv, project_aux, project_aux]
  change ((false ^^ cover k) ^^ false, (B.negativeGauge ^^ false) ^^ A.negativeGauge) = _
  simp [Bool.xor_comm]

theorem frameElement_injective (A B : Point) : Function.Injective (frameElement A B) := by
  intro k l he
  exact QuaternionGroup.a.inj (mul_left_cancel (mul_right_cancel he))

theorem frameElement_add_deck (A B : Point) (k : ZMod 4) :
    frameElement A B (k + 2) = frameElement A B k * deck := by
  change aux B.negativeGauge * (QuaternionGroup.a k * deck) * (aux A.negativeGauge)⁻¹ = _
  rw [frameElement, ← mul_assoc, mul_assoc _ deck, deck_comm, ← mul_assoc]

/-- Exactly the lifts with the right change of auxiliary direction have
a relative coefficient, which is then unique. -/
theorem frameElement_iff (A B : Point) (q : FrameLifts) :
    (∃! k, frameElement A B k = q) ↔ (project q).2 = (A.negativeGauge ^^ B.negativeGauge) := by
  constructor
  · rintro ⟨k, rfl, _⟩
    rw [project_frameElement]
  · intro h
    obtain ⟨k, hk⟩ := cover_surjective (project q).1
    have he : project q = project (frameElement A B k) := by
      rw [project_frameElement, hk, ← h]
    have hex : ∃ l, frameElement A B l = q := by
      rcases (project_fiber _ _).mp he with e | e
      · exact ⟨k, e.symm⟩
      · exact ⟨k + 2, (frameElement_add_deck A B k).trans e.symm⟩
    obtain ⟨l, hl⟩ := hex
    exact ⟨l, hl, fun m hm => frameElement_injective A B (hm.trans hl.symm)⟩

@[simp] theorem frameElement_zero (A : Point) : frameElement A A 0 = 1 := by
  change aux A.negativeGauge * 1 * (aux A.negativeGauge)⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

theorem frameElement_comp (A B C : Point) (l k : ZMod 4) :
    frameElement A C (l + k) = frameElement B C l * frameElement A B k := by
  change aux C.negativeGauge * (QuaternionGroup.a l * QuaternionGroup.a k) * (aux A.negativeGauge)⁻¹ = _
  unfold frameElement
  group

theorem frameElement_inv (A B : Point) (k : ZMod 4) :
    frameElement B A (-k) = (frameElement A B k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← frameElement_comp, neg_add_cancel, frameElement_zero]

/-- The change of conjugate frame absorbs inversion of the coefficient
and the two endpoint gauges. -/
theorem frameElement_bar (A B : Point) (k : ZMod 4) :
    frameElement (bar A) (bar B) (gaugeIndex A + gaugeIndex B - k) = frameElement A B k := by
  rcases A with ⟨a, d⟩
  rcases B with ⟨b, e⟩
  revert a d b e k
  decide

theorem frameElement_dual (A B : Point) (k : ZMod 4) : frameElement (dual A) (dual B) k = frameElement A B k :=
    rfl

end Wormholes.PinPoint.Stable

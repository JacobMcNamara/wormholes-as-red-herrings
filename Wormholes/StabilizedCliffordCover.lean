module

public import Wormholes.StabilizedCliffordPin

/-!
# The full preimage of diagonal actions on the real Clifford plane

For the negative definite plane, a pin element fixing both vectors under
the twisted adjoint is a scalar of square one. Consequently every lift of
a diagonal action in Mathlib's pin group is one of the quaternion lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPoint.Stable

open CliffordAlgebra
open CliffordAlgebraQuaternion (ofQuaternion toQuaternion)

theorem involute_quaternion (a b c d : ℝ) :
    involute (ofQuaternion (⟨a, b, c, d⟩ : Quaternion ℝ)) =
      ofQuaternion (⟨a, -b, -c, d⟩ : Quaternion ℝ) := by
  simp [map_smul]

/-- The twisted centralizer of the vector plane consists of scalars. -/
theorem twisted_centralizer (x : CliffordAlgebra plane)
    (ht : involute x * tangent = tangent * x)
    (ha : involute x * auxiliary = auxiliary * x) :
    ∃ a : ℝ, x = algebraMap ℝ (CliffordAlgebra plane) a := by
  obtain ⟨a, b, c, d, hx⟩ : ∃ a b c d : ℝ,
      x = ofQuaternion (⟨a, b, c, d⟩ : Quaternion ℝ) := by
    have he : ofQuaternion (toQuaternion x : Quaternion ℝ) = x :=
      CliffordAlgebraQuaternion.ofQuaternion_toQuaternion _
    rcases hq : (toQuaternion x : Quaternion ℝ) with ⟨a, b, c, d⟩
    rw [hq] at he
    exact ⟨a, b, c, d, he.symm⟩
  subst x
  erw [involute_quaternion] at ht ha
  have t := congrArg (toQuaternion (c₁ := (-1 : ℝ)) (c₂ := -1)) ht
  have s := congrArg (toQuaternion (c₁ := (-1 : ℝ)) (c₂ := -1)) ha
  erw [map_mul, map_mul, tangent,
    CliffordAlgebraQuaternion.toQuaternion_ofQuaternion,
    CliffordAlgebraQuaternion.toQuaternion_ofQuaternion,
    CliffordAlgebraQuaternion.toQuaternion_ι, QuaternionAlgebra.mk_mul_mk,
    QuaternionAlgebra.mk_mul_mk] at t
  erw [map_mul, map_mul, auxiliary,
    CliffordAlgebraQuaternion.toQuaternion_ofQuaternion,
    CliffordAlgebraQuaternion.toQuaternion_ofQuaternion,
    CliffordAlgebraQuaternion.toQuaternion_ι, QuaternionAlgebra.mk_mul_mk,
    QuaternionAlgebra.mk_mul_mk] at s
  have hb : b = 0 := by
    have e := congrArg QuaternionAlgebra.re t
    simp at e
    linarith
  have hc : c = 0 := by
    have e := congrArg QuaternionAlgebra.re s
    simp at e
    linarith
  have hd : d = 0 := by
    have e := congrArg QuaternionAlgebra.imJ t
    simp at e
    linarith
  refine ⟨a, ?_⟩
  simp [hb, hc, hd, plane]
  rfl

/-- A pin element with trivial twisted action is one of the two scalar lifts. -/
theorem pin_kernel (p : pinGroup plane)
    (h : ∀ v, involute (p : CliffordAlgebra plane) * ι plane v = ι plane v * p) :
    p = 1 ∨ p = pin deck := by
  obtain ⟨a, ha⟩ := twisted_centralizer p (h (1, 0)) (h (0, 1))
  have hsq : a ^ 2 = 1 := by
    have hs := pinGroup.star_mul_self_of_mem p.property
    rw [ha, CliffordAlgebra.star_algebraMap] at hs
    apply (algebraMap ℝ (CliffordAlgebra plane)).injective
    rwa [sq, map_mul, map_one]
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · left
    exact Subtype.ext (ha.trans (map_one _))
  · right
    apply Subtype.ext
    rw [ha, pin_val, clifford_deck, map_neg, map_one]

/-- Pin elements acting by the specified pair of coordinate signs. -/
def Carries (p : pinGroup plane) (b : Bool × Bool) : Prop :=
  ∀ v, involute (p : CliffordAlgebra plane) * ι plane v * ↑(p⁻¹) = ι plane (diagonal b v)

theorem carries_iff_intertwines (p : pinGroup plane) (b : Bool × Bool) :
    Carries p b ↔ ∀ v,
      involute (p : CliffordAlgebra plane) * ι plane v = ι plane (diagonal b v) * p := by
  constructor
  · intro h v
    rw [← h v, mul_assoc _ (↑(p⁻¹) : CliffordAlgebra plane),
      ← pinGroup.star_eq_inv, pinGroup.coe_star, pinGroup.coe_star_mul_self, mul_one]
  · intro h v
    rw [h, mul_assoc, ← pinGroup.star_eq_inv, pinGroup.coe_mul_star_self, mul_one]

theorem diagonal_twice (b : Bool × Bool) (v : ℝ × ℝ) : diagonal b (diagonal b v) = v := by
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> simp [diagonal]

theorem carries_iff (p : pinGroup plane) (b : Bool × Bool) :
    Carries p b ↔ ∃! q : FrameLifts, pin q = p ∧ project q = b := by
  rw [carries_iff_intertwines]
  constructor
  · intro h
    obtain ⟨q, rfl⟩ := project_surjective b
    have htriv : p * pin q = 1 ∨ p * pin q = pin deck := by
      apply pin_kernel
      intro v
      rw [Submonoid.coe_mul, pin_val, map_mul, mul_assoc, clifford_intertwines,
        ← mul_assoc, h, diagonal_twice, mul_assoc]
    have hex : ∃ r : FrameLifts, pin r = p ∧ project r = project q := by
      rcases htriv with ht | ht
      · exact ⟨q⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left ht).symm,
          project_inv q⟩
      · exact ⟨deck * q⁻¹, by rw [map_mul, map_inv, ← ht, mul_inv_cancel_right],
          by simp [project_mul]⟩
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, hr, fun s hs => pin_injective (hs.1.trans hr.1.symm)⟩
  · rintro ⟨q, ⟨rfl, rfl⟩, _⟩
    exact clifford_intertwines q

theorem pin_carries (q : FrameLifts) : Carries (pin q) (project q) :=
  (carries_iff _ _).mpr ⟨q, ⟨rfl, rfl⟩, fun _ h => pin_injective h.1⟩

/-- There are exactly two lifts of each diagonal action inside the pin group. -/
theorem carries_two (b : Bool × Bool) :
    ∃ p : pinGroup plane, p ≠ p * pin deck ∧
      ∀ r : pinGroup plane, Carries r b ↔ r = p ∨ r = p * pin deck := by
  obtain ⟨q, rfl⟩ := project_surjective b
  refine ⟨pin q, ?_, ?_⟩
  · rw [← map_mul]
    exact pin_injective.ne (project_two_distinct q)
  · intro r
    rw [← map_mul]
    constructor
    · intro hr
      obtain ⟨t, ⟨rfl, ht⟩, _⟩ := (carries_iff _ _).mp hr
      exact ((project_fiber t q).mp ht).imp (congrArg pin) (congrArg pin)
    · rintro (rfl | rfl)
      · exact pin_carries _
      · simpa [project_mul] using pin_carries (q * deck)

/-- This sign holds for an arbitrary lift of a nontrivial diagonal reversal. -/
theorem pin_square_of_reversal {p : pinGroup plane} {b : Bool × Bool}
    (h : Carries p b) (hb : b ≠ (false, false)) :
    (p : CliffordAlgebra plane) * p = -1 := by
  obtain ⟨q, ⟨rfl, rfl⟩, _⟩ := (carries_iff _ _).mp h
  rw [pin_val, ← map_mul, square_of_reversal _ hb, clifford_deck]

/-- Point maps parametrize all pin lifts transporting both marked axes. -/
theorem pin_realize_iff (A B : Point) (p : pinGroup plane) :
    (∃! f : Iso A B, pin (realize f) = p) ↔ Carries p (A.negativeNormal ^^ B.negativeNormal,
      A.negativeGauge ^^ B.negativeGauge) := by
  rw [carries_iff]
  constructor
  · rintro ⟨f, rfl, _⟩
    exact ⟨realize f, ⟨rfl, project_realize f⟩, fun q h => pin_injective h.1⟩
  · rintro ⟨q, ⟨rfl, hq⟩, _⟩
    obtain ⟨f, hf, hu⟩ := (realize_iff A B q).mpr hq
    exact ⟨f, congrArg pin hf, fun g hg => hu g (pin_injective hg)⟩

/-- The actual equivalence of presented point maps with the corresponding pin lifts. -/
def pinRealizeEquiv (A B : Point) :
    Iso A B ≃ {p : pinGroup plane // Carries p (A.negativeNormal ^^ B.negativeNormal,
      A.negativeGauge ^^ B.negativeGauge)} :=
  Equiv.ofBijective (fun f => ⟨pin (realize f), project_realize f ▸ pin_carries (realize f)⟩) (by
    constructor
    · intro f g h
      exact realize_injective _ _ (pin_injective (congrArg Subtype.val h))
    · rintro ⟨p, hp⟩
      obtain ⟨f, hf, _⟩ := (pin_realize_iff _ _ p).mpr hp
      exact ⟨f, Subtype.ext hf⟩)

@[simp] theorem pinRealizeEquiv_val {A B : Point} (f : Iso A B) :
    (pinRealizeEquiv A B f).val = pin (realize f) := rfl

end Wormholes.PinPoint.Stable

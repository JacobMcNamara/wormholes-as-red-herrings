module

public import Wormholes.PinPoint

/-!
# The twofold cover of O(1) at a Pin⁻ point

Directions are encoded by booleans under exclusive-or. Elements of
the covering group are residues modulo four, acting on the spin frame
by powers of `i`. The two lifts of a reflection both square to the
nontrivial element of the kernel.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace Wormholes.PinPoint

def cover (k : ZMod 4) : Bool := decide (k.val % 2 = 1)

def lift (k : ZMod 4) : ℂ := Complex.I ^ k.val

theorem cover_surjective : Function.Surjective cover := by
  intro b
  cases b
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

theorem cover_add : ∀ k l : ZMod 4, cover (k + l) = (cover k ^^ cover l) := by decide

theorem cover_fiber : ∀ k l : ZMod 4, cover k = cover l ↔ k = l ∨ k = l + 2 := by decide

theorem cover_double : ∀ k : ZMod 4, k + k = if cover k then 2 else 0 := by decide

theorem cover_two_distinct : ∀ k : ZMod 4, k ≠ k + 2 := by decide

@[simp] theorem lift_zero : lift 0 = 1 := by change Complex.I ^ 0 = 1; rw [pow_zero]

@[simp] theorem lift_one : lift 1 = Complex.I := by change Complex.I ^ 1 = _; rw [pow_one]

@[simp] theorem lift_two : lift 2 = -1 := Complex.I_sq

theorem lift_add (k l : ZMod 4) : lift (k + l) = lift k * lift l := by
  have h : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq, neg_sq, one_pow]
  have he (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, h, one_pow, mul_one]
  rw [lift, ZMod.val_add, he, pow_add]
  rfl

theorem lift_sq (k : ZMod 4) : lift k ^ 2 = sign (cover k) := by
  rw [pow_two, ← lift_add, cover_double]
  cases cover k <;> simp [sign]

theorem lift_fourth (k : ZMod 4) : lift k ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, lift_sq, sign_sq]

theorem lift_neg (k : ZMod 4) : lift (-k) = conj (lift k) := by
  rw [← inv_of_fourth (lift_fourth k)]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← lift_add, add_neg_cancel, lift_zero]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at *

theorem lift_injective : Function.Injective lift := by
  intro k l h
  have hc : cover k = cover l := by
    apply sign_injective
    rw [← lift_sq, ← lift_sq, h]
  rcases (cover_fiber k l).mp hc with e | e
  · exact e
  · rw [e, lift_add, lift_two, mul_neg_one] at h
    have hz := neg_eq_self.mp h
    have hf := lift_fourth l
    rw [hz, zero_pow (by decide : 4 ≠ 0)] at hf
    exact (zero_ne_one hf).elim

/-- The fourth-root presentation has exactly the four labels of the
cover. -/
theorem exists_unique_lift {z : ℂ} (h : z ^ 4 = 1) : ∃! k, lift k = z := by
  have hex : ∃ k, lift k = z := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_eq_one_iff] at h
    rcases h with h | h
    · rcases sq_eq_one_iff.mp h with h | h
      · exact ⟨0, lift_zero.trans h.symm⟩
      · exact ⟨2, lift_two.trans h.symm⟩
    · rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg] at h
      rcases h with h | h
      · exact ⟨1, lift_one.trans h.symm⟩
      · exact ⟨-1, by rw [lift_neg, lift_one, Complex.conj_I, h]⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun l hl => lift_injective (hl.trans hk.symm)⟩

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

variable {A B : Point}

/-- Underlying normal action of an isomorphism. -/
theorem Iso.lift_exists (f : Iso A B) :
    ∃ k, lift k = f.label ∧ cover k = (A.negativeNormal ^^ B.negativeNormal) := by
  obtain ⟨k, hk, _⟩ := exists_unique_lift f.fourth
  refine ⟨k, hk, sign_injective ?_⟩
  rw [← lift_sq, hk, f.sq, sign_xor]
  rfl

/-- Transport reverses one of the outward normals. -/
theorem Interval.lift_exists (t : Interval A B) :
    ∃ k, lift k = t.label ∧ cover k = !(A.negativeNormal ^^ B.negativeNormal) := by
  obtain ⟨k, hk, _⟩ := exists_unique_lift t.fourth
  refine ⟨k, hk, sign_injective ?_⟩
  rw [← lift_sq, hk, t.sq, sign_not, sign_xor]
  rfl

def gaugeIndex (A : Point) : ZMod 4 := if A.negativeGauge then 2 else 0

theorem lift_gaugeIndex (A : Point) : lift (gaugeIndex A) = gauge A := by
  unfold gaugeIndex gauge sign
  cases A.negativeGauge <;> simp

/-- The action of conjugation on the group is inversion, adjusted by
the two chosen endpoint frames. -/
theorem barIso_lift (f : Iso A B) (k : ZMod 4) (hk : lift k = f.label) :
    lift (gaugeIndex A + gaugeIndex B - k) = (barIso f).label := by
  rw [sub_eq_add_neg, lift_add, lift_add, lift_neg, lift_gaugeIndex,
    lift_gaugeIndex, hk, barIso_label]

end Wormholes.PinPoint

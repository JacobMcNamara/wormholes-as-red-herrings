module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Removing a bound by iterated squaring

A norm bound by a second norm satisfying a mixed product inequality
improves to contractivity in the first norm. This applies to both
finite matrix compressions and Hilbert–Schmidt ideals.
-/

public section

namespace WStar

/-- Think of `p` as operator norm, `q` as the norm of an image, `r`
as a coarse bound and `y` as the product of `x` with its adjoint. -/
theorem le_of_iterated_squaring {X : Type*} (p q r : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x) (h : ∀ x, q x ≤ r x)
    (step : ∀ x, ∃ y, p y ≤ p x ^ 2 ∧ q x ^ 2 ≤ q y ∧ r y ≤ r x * p x) (x : X) :
    q x ≤ p x := by
  have bound (n : ℕ) (z : X) :
      q z ^ (2 ^ n) ≤ r z * p z ^ (2 ^ n - 1 : ℕ) := by
    induction n generalizing z with
    | zero => simpa using h z
    | succ n ih =>
      obtain ⟨y, h₁, h₂, h₃⟩ := step z
      rw [pow_succ', pow_mul]
      refine (pow_le_pow_left₀ (sq_nonneg _) h₂ _).trans ((ih y).trans ?_)
      refine (mul_le_mul h₃ (pow_le_pow_left₀ (hp y) h₁ _)
        (pow_nonneg (hp y) _) (mul_nonneg (hr z) (hp z))).trans_eq ?_
      rw [mul_assoc, ← pow_mul, ← pow_succ']
      have := Nat.two_pow_pos n
      congr 2
      omega
  rcases (hp x).eq_or_lt with hx | hx
  · have e := bound 1 x
    rw [← hx] at e ⊢
    exact le_of_sq_le_sq (by simpa using e) le_rfl
  by_contra! he
  have ht := (one_lt_div hx).mpr he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r x / p x) ht
  have hn' := hn.trans_le (pow_le_pow_right₀ ht.le Nat.lt_two_pow_self.le)
  rw [div_pow, div_lt_div_iff₀ hx (pow_pos hx _)] at hn'
  refine (not_lt_of_ge ?_) hn'
  apply (mul_le_mul_of_nonneg_right (bound n x) hx.le).trans_eq
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.two_pow_pos n)]

/-- A uniformly bounded map compatible with squaring has bound one. -/
theorem contractive_of_squaring {X : Type*} (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, q x ≤ K * p x)
    (step : ∀ x, ∃ y, p y ≤ p x ^ 2 ∧ q x ^ 2 ≤ q y) (x : X) : q x ≤ p x := by
  apply le_of_iterated_squaring p q (fun z => K * p z) hp
    (fun z => mul_nonneg hK (hp z)) h _ x
  intro z
  obtain ⟨y, hy, hq⟩ := step z
  exact ⟨y, hy, hq, (mul_le_mul_of_nonneg_left hy hK).trans_eq
    (by rw [sq, mul_assoc])⟩

end WStar

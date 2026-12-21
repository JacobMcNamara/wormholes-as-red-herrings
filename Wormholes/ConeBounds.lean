module
public import Mathlib

/-!
# Bounds in a total algebraic cone

A total subsemiring contains every square and every nonnegative real
constant. If its algebra generators satisfy the indicated quadratic bounds,
every algebra element has a two-sided real bound in the same subsemiring.
-/
public section
namespace Wormholes

/-- Totality puts the square of every ring element in the subsemiring. -/
theorem cone_square {A : Type*} [CommRing A] (P : Subsemiring A)
    (ht : ∀ x : A, x ∈ P ∨ -x ∈ P) (x : A) : x * x ∈ P := by
  rcases ht x with hx | hx
  · exact P.mul_mem hx hx
  · simpa only [neg_mul_neg] using P.mul_mem hx hx

/-- Every nonnegative real constant is a square in a real algebra. -/
theorem cone_nonneg_map {A : Type*} [CommRing A] [Algebra ℝ A] (P : Subsemiring A)
    (ht : ∀ x : A, x ∈ P ∨ -x ∈ P) {r : ℝ} (hr : 0 ≤ r) : algebraMap ℝ A r ∈ P := by
  have h := cone_square P ht (algebraMap ℝ A (Real.sqrt r))
  rwa [← map_mul, Real.mul_self_sqrt hr] at h

/-- A positive scalar factor of two may be removed inside the cone. -/
theorem cone_half {A : Type*} [CommRing A] [Algebra ℝ A] (P : Subsemiring A)
    (ht : ∀ x : A, x ∈ P ∨ -x ∈ P) {x : A} (hx : 2 * x ∈ P) : x ∈ P := by
  have hhalf : algebraMap ℝ A (1 / 2) ∈ P := cone_nonneg_map P ht (by norm_num)
  have hcancel : algebraMap ℝ A (1 / 2) * (2 : A) = 1 := by
    calc
      _ = algebraMap ℝ A ((1 / 2 : ℝ) * 2) := by simp only [map_mul, map_ofNat]
      _ = 1 := by norm_num
  simpa only [← mul_assoc, hcancel, one_mul] using P.mul_mem hhalf hx

/-- Quadratically bounded algebra generators yield real two-sided bounds for
all algebra elements. Neither properness of the cone nor an order on `A` is required. -/
theorem cone_bounds {A I : Type*} [CommRing A] [Algebra ℝ A]
    (P : Subsemiring A) (ht : ∀ x : A, x ∈ P ∨ -x ∈ P)
    (v : I → A) (hg : Algebra.adjoin ℝ (Set.range v) = ⊤)
    (hv : ∀ i, 1 - v i * v i ∈ P) :
    ∀ x : A, ∃ r : ℝ, algebraMap ℝ A r + x ∈ P ∧ algebraMap ℝ A r - x ∈ P := by
  intro x
  have hx : x ∈ Algebra.adjoin ℝ (Set.range v) := by rw [hg]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨1, ?_, ?_⟩
    · simp only [map_one]
      apply cone_half P ht
      convert P.add_mem (cone_square P ht (1 + v i)) (hv i) using 1
      ring
    · simp only [map_one]
      apply cone_half P ht
      convert P.add_mem (cone_square P ht (1 - v i)) (hv i) using 1
      ring
  | algebraMap r =>
    refine ⟨|r|, ?_, ?_⟩
    · have h := cone_nonneg_map (A := A) P ht (show 0 ≤ |r| + r by linarith [neg_le_abs r])
      simpa only [map_add] using h
    · have h := cone_nonneg_map (A := A) P ht (show 0 ≤ |r| - r by linarith [le_abs_self r])
      simpa only [map_sub] using h
  | add y z _ _ hy hz =>
    obtain ⟨r,hrp,hrm⟩ := hy
    obtain ⟨s,hsp,hsm⟩ := hz
    refine ⟨r+s, ?_, ?_⟩
    · rw [map_add]
      convert P.add_mem hrp hsp using 1
      ring
    · rw [map_add]
      convert P.add_mem hrm hsm using 1
      ring
  | mul y z _ _ hy hz =>
    obtain ⟨r,hrp,hrm⟩ := hy
    obtain ⟨s,hsp,hsm⟩ := hz
    refine ⟨r*s, ?_, ?_⟩
    · apply cone_half P ht
      rw [map_mul]
      convert P.add_mem (P.mul_mem hrp hsp) (P.mul_mem hrm hsm) using 1
      ring
    · apply cone_half P ht
      rw [map_mul]
      convert P.add_mem (P.mul_mem hrp hsm) (P.mul_mem hrm hsp) using 1
      ring

end Wormholes

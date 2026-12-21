module

public import Mathlib

/-!
# A real character of a bounded total cone

The supremum of the real lower bounds of an algebra element is its
standard part. Every element differs infinitesimally from that real
number. Boundedness makes the infinitesimals an ideal, so standard parts
preserve the ring operations and the given real scalars.
-/

@[expose] public noncomputable section

namespace Wormholes.ConeCharacter

variable {A : Type*} [CommRing A] [Algebra ℝ A] (P : Subsemiring A)

def Bounds (x : A) (r : ℝ) : Prop :=
  algebraMap ℝ A r + x ∈ P ∧ algebraMap ℝ A r - x ∈ P

def Infinitesimal (x : A) : Prop := ∀ ε : ℝ, 0 < ε → Bounds P x ε

variable (hn : (-1 : A) ∉ P) (ht : ∀ x : A, x ∈ P ∨ -x ∈ P)
  (hb : ∀ x : A, ∃ r : ℝ, Bounds P x r)

include ht in
theorem scalar_nonneg (r : ℝ) (hr : 0 ≤ r) : algebraMap ℝ A r ∈ P := by
  have hsq (x : A) : x * x ∈ P := by
    rcases ht x with hx | hx
    · exact P.mul_mem hx hx
    · simpa only [neg_mul_neg] using P.mul_mem hx hx
  have h := hsq (algebraMap ℝ A (Real.sqrt r))
  rwa [← map_mul, Real.mul_self_sqrt hr] at h

include hn ht in
theorem scalar_mem (r : ℝ) : algebraMap ℝ A r ∈ P ↔ 0 ≤ r := by
  refine ⟨?_, scalar_nonneg P ht r⟩
  intro hr
  by_contra h
  have hneg : r < 0 := lt_of_not_ge h
  have hi := scalar_nonneg P ht ((-r)⁻¹) (inv_nonneg.mpr (neg_nonneg.mpr hneg.le))
  have hm := P.mul_mem hr hi
  have he : r * (-r)⁻¹ = -1 := by
    rw [inv_neg, mul_neg, mul_inv_cancel₀ (ne_of_lt hneg)]
  exact hn (by simpa only [← map_mul, he, map_neg, map_one] using hm)

theorem bounds_add {x y : A} {r s : ℝ} (hx : Bounds P x r) (hy : Bounds P y s) :
    Bounds P (x + y) (r + s) := by
  constructor
  · convert P.add_mem hx.1 hy.1 using 1; rw [map_add]; ring
  · convert P.add_mem hx.2 hy.2 using 1; rw [map_add]; ring

theorem bounds_neg {x : A} {r : ℝ} (hx : Bounds P x r) : Bounds P (-x) r := by
  simpa only [Bounds, sub_neg_eq_add, ← sub_eq_add_neg] using And.intro hx.2 hx.1

include ht in
theorem bounds_mul {x y : A} {r s : ℝ} (hx : Bounds P x r) (hy : Bounds P y s) :
    Bounds P (x * y) (r * s) := by
  let c : A := algebraMap ℝ A (1 / 2)
  have hc : c ∈ P := scalar_nonneg P ht _ (by norm_num)
  have hone : c + c = 1 := by
    dsimp [c]
    rw [← map_add]
    norm_num
  constructor
  · have hh := P.mul_mem hc (P.add_mem (P.mul_mem hx.1 hy.1) (P.mul_mem hx.2 hy.2))
    convert hh using 1
    rw [map_mul]
    calc
      _ = (c + c) * (algebraMap ℝ A r * algebraMap ℝ A s + x * y) := by
        rw [hone, one_mul]
      _ = _ := by ring
  · have hh := P.mul_mem hc (P.add_mem (P.mul_mem hx.1 hy.2) (P.mul_mem hx.2 hy.1))
    convert hh using 1
    rw [map_mul]
    calc
      _ = (c + c) * (algebraMap ℝ A r * algebraMap ℝ A s - x * y) := by
        rw [hone, one_mul]
      _ = _ := by ring

include ht in
theorem bounds_mono {x : A} {r s : ℝ} (hx : Bounds P x r) (hrs : r ≤ s) :
    Bounds P x s := by
  have h := scalar_nonneg P ht (s - r) (sub_nonneg.mpr hrs)
  constructor
  · convert P.add_mem h hx.1 using 1; rw [map_sub]; ring
  · convert P.add_mem h hx.2 using 1; rw [map_sub]; ring

include ht in
theorem infinitesimal_zero : Infinitesimal P (0 : A) := by
  intro ε hε
  simpa only [Bounds, add_zero, sub_zero, and_self] using scalar_nonneg P ht ε hε.le

theorem infinitesimal_add {x y : A} (hx : Infinitesimal P x) (hy : Infinitesimal P y) :
    Infinitesimal P (x + y) := by
  intro ε hε
  convert bounds_add P (hx (ε / 2) (half_pos hε)) (hy (ε / 2) (half_pos hε)) using 1; ring

theorem infinitesimal_neg {x : A} (hx : Infinitesimal P x) : Infinitesimal P (-x) :=
  fun ε hε => bounds_neg P (hx ε hε)

include ht hb in
theorem infinitesimal_mul_left (a : A) {x : A} (hx : Infinitesimal P x) :
    Infinitesimal P (a * x) := by
  obtain ⟨r, hr⟩ := hb a
  let M : ℝ := max r 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hbound : Bounds P a M := bounds_mono P ht hr (le_max_left r 1)
  intro ε hε
  have h := bounds_mul P ht hbound (hx (ε / M) (div_pos hε hM))
  rwa [mul_div_cancel₀ ε (ne_of_gt hM)] at h

/-- Elements smaller than every positive real bound form an ideal. -/
def infinitesimalIdeal (ht : ∀ x : A, x ∈ P ∨ -x ∈ P)
    (hb : ∀ x : A, ∃ r : ℝ, Bounds P x r) : Ideal A where
  carrier := {x | Infinitesimal P x}
  zero_mem' := infinitesimal_zero P ht
  add_mem' := infinitesimal_add P
  smul_mem' := infinitesimal_mul_left P ht hb

include hn ht in
theorem infinitesimal_scalar {r : ℝ} (h : Infinitesimal P (algebraMap ℝ A r)) : r = 0 := by
  by_contra hr
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hx := (h (-r / 2) (by linarith)).1
    have hn := (scalar_mem P hn ht (-r / 2 + r)).mp (by simpa only [map_add] using hx)
    linarith
  · have hx := (h (r / 2) (half_pos hpos)).2
    have hn := (scalar_mem P hn ht (r / 2 - r)).mp (by simpa only [map_sub] using hx)
    linarith

def lowerSet (x : A) : Set ℝ := {r | x - algebraMap ℝ A r ∈ P}

def standardPart (x : A) : ℝ := sSup (lowerSet P x)

include hn ht in
theorem lower_le_upper {x : A} {r s : ℝ}
    (hr : x - algebraMap ℝ A r ∈ P) (hs : algebraMap ℝ A s - x ∈ P) : r ≤ s := by
  apply sub_nonneg.mp
  apply (scalar_mem P hn ht (s - r)).mp
  convert P.add_mem hr hs using 1; rw [map_sub]; ring

include hb in
theorem lower_nonempty (x : A) : (lowerSet P x).Nonempty := by
  obtain ⟨r, hr, _⟩ := hb x
  exact ⟨-r, by simpa only [lowerSet, Set.mem_ofPred_eq, map_neg, sub_neg_eq_add, add_comm]
    using hr⟩

include hn ht hb in
theorem lower_bddAbove (x : A) : BddAbove (lowerSet P x) := by
  obtain ⟨r, _, hr⟩ := hb x
  exact ⟨r, fun s hs => lower_le_upper P hn ht hs hr⟩

include ht hb in
theorem lower_mem_of_lt {x : A} {r : ℝ} (hr : r < standardPart P x) :
    x - algebraMap ℝ A r ∈ P := by
  obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup (lower_nonempty P hb x) hr
  change x - algebraMap ℝ A s ∈ P at hs
  convert P.add_mem hs (scalar_nonneg P ht (s - r) (sub_nonneg.mpr hrs.le)) using 1
  rw [map_sub]
  ring

include hn ht hb in
theorem upper_mem_of_lt {x : A} {r : ℝ} (hr : standardPart P x < r) :
    algebraMap ℝ A r - x ∈ P := by
  rcases ht (x - algebraMap ℝ A r) with h | h
  · exact (hr.not_ge (le_csSup (lower_bddAbove P hn ht hb x) h)).elim
  · simpa only [neg_sub] using h

include hn ht hb in
theorem standardPart_infinitesimal (x : A) :
    Infinitesimal P (x - algebraMap ℝ A (standardPart P x)) := by
  intro ε hε
  constructor
  · have h := lower_mem_of_lt P ht hb (x := x)
      (show standardPart P x - ε < standardPart P x by linarith)
    convert h using 1; rw [map_sub]; ring
  · have h := upper_mem_of_lt P hn ht hb (x := x)
      (show standardPart P x < standardPart P x + ε by linarith)
    convert h using 1; rw [map_add]; ring

include hn ht hb in
theorem standardPart_eq_of_infinitesimal (x : A) (r : ℝ)
    (h : Infinitesimal P (x - algebraMap ℝ A r)) : standardPart P x = r := by
  have hi := infinitesimal_add P h
    (infinitesimal_neg P (standardPart_infinitesimal P hn ht hb x))
  have hs : Infinitesimal P (algebraMap ℝ A (standardPart P x - r)) := by
    convert hi using 1; rw [map_sub]; ring
  exact sub_eq_zero.mp (infinitesimal_scalar P hn ht hs)

include hn ht hb in
theorem standardPart_scalar (r : ℝ) : standardPart P (algebraMap ℝ A r) = r := by
  apply standardPart_eq_of_infinitesimal P hn ht hb
  simpa only [sub_self] using infinitesimal_zero P ht

include hn ht hb in
theorem standardPart_add (x y : A) :
    standardPart P (x + y) = standardPart P x + standardPart P y := by
  apply standardPart_eq_of_infinitesimal P hn ht hb
  convert infinitesimal_add P (standardPart_infinitesimal P hn ht hb x)
    (standardPart_infinitesimal P hn ht hb y) using 1
  rw [map_add]
  ring

include hn ht hb in
theorem standardPart_mul (x y : A) :
    standardPart P (x * y) = standardPart P x * standardPart P y := by
  apply standardPart_eq_of_infinitesimal P hn ht hb
  have hx := infinitesimal_mul_left P ht hb (algebraMap ℝ A (standardPart P y))
    (standardPart_infinitesimal P hn ht hb x)
  have hy := infinitesimal_mul_left P ht hb x (standardPart_infinitesimal P hn ht hb y)
  convert infinitesimal_add P hx hy using 1
  rw [map_mul]
  ring

end Wormholes.ConeCharacter

namespace Wormholes

/-- A proper total cone, with real bounds for every element, admits a real character. -/
theorem exists_cone_character {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : Subsemiring A) (hn : (-1 : A) ∉ P)
    (ht : ∀ x : A, x ∈ P ∨ -x ∈ P)
    (hb : ∀ x : A, ∃ r : ℝ,
      algebraMap ℝ A r + x ∈ P ∧ algebraMap ℝ A r - x ∈ P) :
    Nonempty (A →ₐ[ℝ] ℝ) := by
  refine ⟨{
    toFun := ConeCharacter.standardPart P
    map_one' := ?_
    map_mul' := ConeCharacter.standardPart_mul P hn ht hb
    map_zero' := ?_
    map_add' := ConeCharacter.standardPart_add P hn ht hb
    commutes' := ?_
  }⟩
  · simpa only [map_one] using ConeCharacter.standardPart_scalar P hn ht hb 1
  · simpa only [map_zero] using ConeCharacter.standardPart_scalar P hn ht hb 0
  · intro r
    change ConeCharacter.standardPart P (algebraMap ℝ A r) = r
    exact ConeCharacter.standardPart_scalar P hn ht hb r

end Wormholes

module

public import SpectralMoments.MomentSpectrum
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Real spans of paired operators

A positive symmetric matrix of mixed moments on generators yields the
variance inequality throughout their real span. Componentwise multiplication
then gives the doubling estimates for the shifted product, without choosing
an involution on the entire Banach algebra.
-/

@[expose] public noncomputable section

namespace SpectralMoments

variable {ι T : Type*} [Ring T] [Algebra ℝ T]

/-- Real linear span of ordered pairs, with products taken componentwise. -/
def pairSpan (p : ι → T × T) : Submodule ℝ (T × T) :=
  Submodule.span ℝ (Set.range p)

namespace pairSpan

variable (p : ι → T × T)

theorem generator (i : ι) : p i ∈ pairSpan p :=
  Submodule.subset_span ⟨i, rfl⟩

theorem mul_mem (hm : ∀ i j, p i * p j ∈ pairSpan p)
    {a b : T × T} (ha : a ∈ pairSpan p) (hb : b ∈ pairSpan p) :
    a * b ∈ pairSpan p := by
  have h : pairSpan p * pairSpan p ≤ pairSpan p := by
    rw [pairSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hm i j
  exact h (Submodule.mul_mem_mul ha hb)

variable (f : T →ₗ[ℝ] ℝ)

theorem moment_sum {a b : T × T} (ha : a ∈ pairSpan p) (hb : b ∈ pairSpan p)
    (hs : ∀ i j, f ((p i).2 * (p j).1) = f ((p j).2 * (p i).1)) :
    f (a.2 * b.1) = f (b.2 * a.1) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
  simp only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j, smul_comm]

theorem moment_nonneg
    (hp : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * f ((p i).2 * (p j).1))
    {a : T × T} (ha : a ∈ pairSpan p) : 0 ≤ f (a.2 * a.1) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  simp only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    ← mul_assoc]
  refine (hp c.support c).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (c i) (c j)]

/-- Positivity on generator combinations bounds the square of the first moment
throughout the span, using symmetry against the unit. -/
theorem variance (hu : (1 : T × T) ∈ pairSpan p) (hf : f 1 = 1)
    (hs : ∀ i j, f ((p i).2 * (p j).1) = f ((p j).2 * (p i).1))
    (hp : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * f ((p i).2 * (p j).1))
    {a b : T} (ha : (a, b) ∈ pairSpan p) : (f a)^2 ≤ f (b * a) := by
  have hab : f b = f a := by
    simpa using moment_sum p f ha hu hs
  have h := moment_nonneg p f hp ((pairSpan p).sub_mem ha ((pairSpan p).smul_mem (f a) hu))
  change 0 ≤ f ((b - f a • 1) * (a - f a • 1)) at h
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    one_mul, one_mul, mul_one, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul,
    map_smul, hf, hab] at h
  simp only [smul_eq_mul, mul_one] at h
  linarith

end pairSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Mixed positive moments of the real paired span detect generators of
vanishing expectation and nonzero proposed real spectral value. -/
theorem spectrum_ne_singleton_of_pairs
    (p : ι → (E →L[ℂ] E) × (E →L[ℂ] E))
    (hu : 1 ∈ pairSpan p) (hm : ∀ i j, p i * p j ∈ pairSpan p)
    (φ : (E →L[ℂ] E) →L[ℂ] ℂ) (hφ : ∀ L, ‖φ L‖ ≤ ‖L‖) (hf : φ 1 = 1)
    (hs : ∀ i j, (φ ((p i).2 * (p j).1)).re = (φ ((p j).2 * (p i).1)).re)
    (hp : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (φ ((p i).2 * (p j).1)).re)
    (i : ι) (hrev : ((p i).2, (p i).1) ∈ pairSpan p)
    (hcomm : Commute (p i).1 (p i).2) (hi : φ (p i).1 = 0)
    (r : ℝ) (hr : r ≠ 0) : spectrum ℂ (p i).1 ≠ {(r : ℂ)} := by
  let f := Complex.reCLM.toLinearMap.comp (φ.restrictScalars ℝ).toLinearMap
  have hf' : f 1 = 1 := by change (φ 1).re = 1; rw [hf]; rfl
  have hi' : f (p i).1 = 0 := by change (φ (p i).1).re = 0; rw [hi]; rfl
  have hv := @pairSpan.variance _ _ _ _ p f hu hf' hs hp
  let d := (r : ℂ) • (1 : E →L[ℂ] E)
  let a := (p i).1 - d
  let b := (p i).2 - d
  have hd : (d, d) ∈ pairSpan p := by
    unfold d
    rw [Complex.coe_smul]
    exact (pairSpan p).smul_mem r hu
  have ha : (a, b) ∈ pairSpan p :=
    (pairSpan p).sub_mem (pairSpan.generator p i) hd
  have hb : (b, a) ∈ pairSpan p := (pairSpan p).sub_mem hrev hd
  have hba : Commute b a :=
    (hcomm.symm.sub_right ((Commute.one_right _).smul_right (r : ℂ))).sub_left
      ((Commute.one_left a).smul_left (r : ℂ))
  have hq : (b * a, b * a) ∈ pairSpan p := by
    have h : (b * a, a * b) ∈ pairSpan p := pairSpan.mul_mem p hm hb ha
    rwa [← hba.eq] at h
  apply spectrum_ne_singleton_of_moments _ _ r hcomm φ hφ
  · have h : f a = -r := by
      unfold a d
      rw [map_sub, hi', Complex.coe_smul, map_smul, hf', smul_eq_mul, mul_one, zero_sub]
    apply lt_of_lt_of_le _ (hv ha)
    rw [h, neg_sq]
    exact sq_pos_of_ne_zero hr
  · intro n
    have hn : ((b * a)^n, (b * a)^n) ∈ pairSpan p := by
      induction n with
      | zero => rw [pow_zero]; exact hu
      | succ n ih =>
        rw [pow_succ]
        exact pairSpan.mul_mem p hm ih hq
    rw [two_mul, pow_add]
    exact hv hn

end SpectralMoments

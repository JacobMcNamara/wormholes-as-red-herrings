module

public import Wormholes.MonomialMoments
public import Wormholes.PositiveMoments
public import Wormholes.MomentMatrix

/-!
# Finite semidefinite systems on monomial moments

A test involves finitely many polynomials and a finite set of
monomials. It only reads the constant moment, sums of two selected
exponents, and shifts of the generators' supports. Moments outside
these finite sets may be set to zero. No multiplicativity or rank
condition is imposed on the matrix of a test.
-/

@[expose] public noncomputable section

namespace Wormholes

open MvPolynomial
open scoped Classical

variable {I : Type*}

def momentIndices (f : Finset (MvPolynomial I ℝ)) (s : Finset (I →₀ ℕ)) : Finset (I →₀ ℕ) :=
  insert 0 (s.biUnion (fun a => (s ∪ f.biUnion support).image (fun b => a + b)))

def FinitePSD (g : Set (MvPolynomial I ℝ)) : Prop :=
  ∀ f : Finset (MvPolynomial I ℝ), (↑f : Set _) ⊆ g → ∀ s : Finset (I →₀ ℕ),
    ∃ m : (I →₀ ℕ) → ℝ,
      (∀ a ∉ momentIndices f s, m a = 0) ∧ m 0 = 1 ∧
      (Matrix.of (fun a b : ↥s => m (a.val + b.val))).PosSemidef ∧
      ∀ q ∈ f, ∀ a ∈ s, momentRow q a m = 0

theorem finitePSD_of_zero (g : Set (MvPolynomial I ℝ)) (v : I → ℝ)
    (hv : ∀ p ∈ Ideal.span g, eval v p = 0) : FinitePSD g := by
  intro f hf s
  let x := fun a : I →₀ ℕ => eval v (monomial a 1)
  let m := fun a => if a ∈ momentIndices f s then x a else 0
  have hm (a b : I →₀ ℕ) (ha : a ∈ s) (hb : b ∈ s ∪ f.biUnion support) :
      m (a + b) = x (a + b) := by
    exact ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_image_of_mem _ hb⟩))
  refine ⟨m, fun _ ha => ite_eq_right ha, ?_, ?_, ?_⟩
  · have h0 : (0 : I →₀ ℕ) ∈ momentIndices f s := Finset.mem_insert_self _ _
    exact (ite_eq_left h0).trans (map_one (eval v))
  · have he (a b : ↥s) : m (a.val + b.val) = x (a.val + b.val) :=
      hm _ _ a.property (Finset.mem_union_left _ b.property)
    simp only [he]
    exact eval_moment_matrix v s
  · intro q hq a ha
    have he : momentRow q a m = momentRow q a x := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hm a b ha (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hb⟩))]
    rw [he, ← momentLinear_shift]
    change momentLinear (fun i => eval v (monomial i 1)) _ = 0
    rw [momentLinear_eval]
    exact hv _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (hf hq)))

theorem no_certificate_of_finitePSD (g : Set (MvPolynomial I ℝ)) (h : FinitePSD g) :
    ¬ ∃ t : MvPolynomial I ℝ, IsSumSq t ∧ 1 + t ∈ Ideal.span g := by
  apply no_certificate_of_moments
  intro f hf test
  let s : Finset (I →₀ ℕ) := test.biUnion support
  obtain ⟨m,_,h1,hpos,hrows⟩ := h f hf s
  have hs (p : MvPolynomial I ℝ) (hp : p ∈ test) : p.support ⊆ s :=
    fun _ ha => Finset.mem_biUnion.mpr ⟨p,hp,ha⟩
  refine ⟨momentLinear m, (momentLinear_unit m 0).trans h1, ?_, ?_⟩
  · intro p hp
    apply nonneg_square_of_moment_matrix (momentLinear m) s _ p (hs p hp)
    simp only [momentLinear_unit]
    exact hpos
  · intro p hp q hq
    exact momentLinear_multiple m p q (fun a ha => hrows q hq a (hs p hp ha))

end Wormholes

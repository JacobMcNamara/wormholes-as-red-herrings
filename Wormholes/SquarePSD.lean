module

public import Wormholes.FinitePSD
public import Wormholes.SquareNull
public import Wormholes.BoundedRealPoint

/-!
# A single linear equality on each finite moment matrix

If a positive functional annihilates the square of a polynomial, it
annihilates every multiple for which both factors lie in the tested
subspace. Consequently one total mean-square equation suffices for
each finite list of relations. Its entries use only sums of exponents
that already index the moment matrix.
-/

@[expose] public noncomputable section

namespace Wormholes

open MvPolynomial
open scoped Classical

variable {I : Type*}

theorem momentLinear_product (m : (I →₀ ℕ) → ℝ) (p q : MvPolynomial I ℝ) :
    momentLinear m (p * q) = ∑ a ∈ p.support, p.coeff a * momentRow q a m := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : monomial a (p.coeff a) = (p.coeff a) • monomial a (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, smul_mul_assoc, map_smul, momentLinear_shift, smul_eq_mul]

/-- The only unknown scalar entries used by this test are the moments
of sums of two exponents in the finite set, including zero. -/
def SquarePSD (g : Set (MvPolynomial I ℝ)) : Prop :=
  ∀ f : Finset (MvPolynomial I ℝ), (↑f : Set _) ⊆ g →
    ∀ s : Finset (I →₀ ℕ), 0 ∈ s → (∀ q ∈ f, q.support ⊆ s) →
      ∃ m : (I →₀ ℕ) → ℝ, m 0 = 1 ∧
        (Matrix.of (fun a b : ↥s => m (a.val + b.val))).PosSemidef ∧
        (∑ q ∈ f, momentLinear m (q * q)) = 0

theorem squarePSD_of_zero (g : Set (MvPolynomial I ℝ)) (v : I → ℝ)
    (hv : ∀ p ∈ Ideal.span g, eval v p = 0) : SquarePSD g := by
  intro f hf s _ _
  refine ⟨fun a => eval v (monomial a 1), map_one (eval v), eval_moment_matrix v s, ?_⟩
  rw [momentLinear_eval]
  exact Finset.sum_eq_zero fun q hq => hv _ (Ideal.mul_mem_left _ q (Ideal.subset_span (hf hq)))

theorem no_certificate_of_squarePSD (g : Set (MvPolynomial I ℝ)) (h : SquarePSD g) :
    ¬ ∃ t : MvPolynomial I ℝ, IsSumSq t ∧ 1 + t ∈ Ideal.span g := by
  apply no_certificate_of_moments
  intro f hf test
  let s : Finset (I →₀ ℕ) := insert 0 ((f ∪ test).biUnion support)
  have hs (p : MvPolynomial I ℝ) (hp : p ∈ f ∪ test) : p.support ⊆ s :=
    fun _ ha => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)
  have hq (q : MvPolynomial I ℝ) (hq : q ∈ f) := hs q (Finset.mem_union_left _ hq)
  have hp (p : MvPolynomial I ℝ) (hp : p ∈ test) := hs p (Finset.mem_union_right _ hp)
  obtain ⟨m,h1,hmat,hz⟩ := h f hf s (Finset.mem_insert_self _ _) hq
  have hpos (p : MvPolynomial I ℝ) (hs : p.support ⊆ s) : 0 ≤ momentLinear m (p * p) := by
    apply nonneg_square_of_moment_matrix (momentLinear m) s _ p hs
    simp only [momentLinear_unit]
    exact hmat
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun q h' => hpos q (hq q h'))).mp hz
  exact ⟨momentLinear m, (momentLinear_unit m 0).trans h1,
    fun p h' => hpos p (hp p h'), fun p h' q h'' =>
      moment_finite_null_mul _ s hpos p q (hp p h') (hq q h'') (he q h'')⟩

theorem real_point_iff_squarePSD (g : Set (MvPolynomial I ℝ))
    (hb : ∀ i, IsSumSq (1 - residueVar (Ideal.span g) i * residueVar (Ideal.span g) i)) :
    (∃ v : I → ℝ, ∀ p ∈ Ideal.span g, eval v p = 0) ↔ SquarePSD g := by
  refine ⟨fun ⟨v,hv⟩ => squarePSD_of_zero g v hv, fun h => ?_⟩
  exact (real_point_iff_no_certificate _ hb).mpr (no_certificate_of_squarePSD g h)

end Wormholes

module

public import Mathlib

/-!
# Generators, real points, and sums of squares in coordinate rings

For an arbitrary variable type and polynomial ideal, the residue classes
of the variables generate the quotient algebra. Its real algebra maps
are exactly the common real zeros of the ideal. A sum-of-squares
certificate for minus one in the quotient lifts to a polynomial
sum-of-squares certificate modulo the ideal.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {I : Type*} (J : Ideal (MvPolynomial I ℝ))

/-- The coordinate function associated to a variable in the quotient algebra. -/
def residueVar (i : I) : MvPolynomial I ℝ ⧸ J :=
  Ideal.Quotient.mk J (MvPolynomial.X i)

/-- The residue coordinate functions generate the quotient as a real algebra. -/
theorem residue_adjoin : Algebra.adjoin ℝ (Set.range (residueVar J)) = ⊤ := by
  have he : MvPolynomial.aeval (residueVar J) = Ideal.Quotient.mkₐ ℝ J := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, residueVar, Ideal.Quotient.mkₐ_eq_mk]
  rw [Algebra.adjoin_range_eq_range_aeval, he]
  exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective ℝ J)

/-- Real algebra maps on the quotient correspond to common real zeros
of every polynomial in the ideal. -/
theorem residue_point_iff :
    Nonempty ((MvPolynomial I ℝ ⧸ J) →ₐ[ℝ] ℝ) ↔
      ∃ v : I → ℝ, ∀ p ∈ J, MvPolynomial.eval v p = 0 := by
  constructor
  · rintro ⟨φ⟩
    let v : I → ℝ := fun i => φ (residueVar J i)
    have he : φ.comp (Ideal.Quotient.mkₐ ℝ J) = MvPolynomial.aeval v := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X,
        v, residueVar]
    refine ⟨v, fun p hp => ?_⟩
    change MvPolynomial.aeval v p = 0
    rw [← he]
    change φ (Ideal.Quotient.mk J p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · rintro ⟨v, hv⟩
    exact ⟨Ideal.Quotient.liftₐ J (MvPolynomial.aeval v) (fun p hp => hv p hp)⟩

/-- Polynomial sums of squares remain sums of squares in the quotient. -/
theorem residue_sumSq_map {s : MvPolynomial I ℝ} (hs : IsSumSq s) :
    IsSumSq (Ideal.Quotient.mk J s) := by
  induction hs with
  | zero => simpa only [map_zero] using (IsSumSq.zero : IsSumSq (0 : MvPolynomial I ℝ ⧸ J))
  | @sq_add a s hs ih =>
    simpa only [map_add, map_mul] using IsSumSq.sq_add (Ideal.Quotient.mk J a) ih

/-- Every finite sum of squares in the quotient lifts to a polynomial
sum of squares, by lifting each square's root. -/
theorem residue_sumSq_lift {x : MvPolynomial I ℝ ⧸ J} (hx : IsSumSq x) :
    ∃ s : MvPolynomial I ℝ, IsSumSq s ∧ Ideal.Quotient.mk J s = x := by
  induction hx with
  | zero => exact ⟨0, IsSumSq.zero, map_zero _⟩
  | @sq_add a x hx ih =>
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, hs, hsq⟩ := ih
    refine ⟨b * b + s, IsSumSq.sq_add b hs, ?_⟩
    rw [map_add, map_mul, hb, hsq]

/-- Minus one is a sum of squares in the quotient exactly when the ideal
contains one plus a polynomial sum of squares. -/
theorem residue_negative_iff :
    IsSumSq (-1 : MvPolynomial I ℝ ⧸ J) ↔
      ∃ s : MvPolynomial I ℝ, IsSumSq s ∧ 1 + s ∈ J := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := residue_sumSq_lift J h
    refine ⟨s, hs, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_add, map_one, he, add_neg_cancel]
  · rintro ⟨s, hs, hmem⟩
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_add, map_one] at hz
    have he : Ideal.Quotient.mk J s = -1 :=
      eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hz)
    rw [← he]
    exact residue_sumSq_map J hs

end Wormholes

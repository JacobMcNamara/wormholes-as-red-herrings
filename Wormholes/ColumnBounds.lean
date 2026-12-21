module

public import Wormholes.ComplexCoordinates

/-!
# Real coordinate bounds from a unit column relation

The real part of a unit-column equation says that the sum of all squared
real and imaginary coordinates is one. Removing any one squared coordinate
leaves a sum of squares in the quotient by the relations.
-/

@[expose] public noncomputable section

namespace Wormholes.ComplexCoordinates

/-- Every real or imaginary coordinate of a unit column is bounded by one
in the sums-of-squares sense in the quotient ring. -/
theorem column_bound {E I : Type*} [Fintype I] (J : Ideal (Poly E)) (x : I → E)
    (h : ((∑ i, times (conjugate (variableAt (x i))) (variableAt (x i))) - scalar 1).1 ∈ J)
    (i : I) (b : Bool) :
    IsSumSq (1 - (Ideal.Quotient.mk J (MvPolynomial.X (x i, b))) *
      (Ideal.Quotient.mk J (MvPolynomial.X (x i, b)))) := by
  classical
  let q (j : I) (c : Bool) := Ideal.Quotient.mk J (MvPolynomial.X (x j, c))
  let s (j : I) := q j false * q j false + q j true * q j true
  have hsum : (∑ j, s j) = 1 := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa [s, q, times, conjugate, variableAt, scalar, Prod.fst_sum, map_sum, sub_eq_zero] using hz
  have hrest : IsSumSq (∑ j ∈ Finset.univ.erase i, s j) :=
    IsSumSq.sum fun j _ => (IsSumSq.mul_self (q j false)).add (IsSumSq.mul_self (q j true))
  have hsplit : (∑ j ∈ Finset.univ.erase i, s j) + s i = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans hsum
  cases b
  · have he : 1 - q i false * q i false =
        (∑ j ∈ Finset.univ.erase i, s j) + q i true * q i true := by
      rw [← hsplit]
      dsimp only [s]
      ring
    change IsSumSq (1 - q i false * q i false)
    rw [he]
    exact hrest.add (IsSumSq.mul_self (q i true))
  · have he : 1 - q i true * q i true =
        (∑ j ∈ Finset.univ.erase i, s j) + q i false * q i false := by
      rw [← hsplit]
      dsimp only [s]
      ring
    change IsSumSq (1 - q i true * q i true)
    rw [he]
    exact hrest.add (IsSumSq.mul_self (q i false))

end Wormholes.ComplexCoordinates

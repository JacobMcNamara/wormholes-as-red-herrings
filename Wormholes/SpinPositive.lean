module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Complex.Order

/-! A positive unitary operator on a complex Hilbert space is the identity. -/

@[expose] public section

open scoped ComplexOrder

namespace Wormholes

theorem unitary_eq_id_of_positive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : H ≃ₗᵢ[ℂ] H)
    (h : ∀ x, 0 ≤ inner ℂ x (D x)) (x : H) : D x = x := by
  have hreal (y : H) : (starRingEnd ℂ) (inner ℂ y (D y)) = inner ℂ y (D y) := by
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (h y)).2.symm
  have hs : D.toLinearEquiv.toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro y
    change (starRingEnd ℂ) (inner ℂ (D y) y) = inner ℂ (D y) y
    calc
      (starRingEnd ℂ) (inner ℂ (D y) y) = inner ℂ y (D y) := inner_conj_symm _ _
      _ = (starRingEnd ℂ) (inner ℂ y (D y)) := (hreal y).symm
      _ = inner ℂ (D y) y := inner_conj_symm _ _
  have hsq (y : H) : D (D y) = y := by
    apply ext_inner_right ℂ
    intro z
    calc
      inner ℂ (D (D y)) z = inner ℂ (D y) (D z) := hs _ _
      _ = inner ℂ y z := D.inner_map_map _ _
  have hneg : D (x - D x) = -(x - D x) := by
    rw [map_sub, hsq]
    abel
  have hn := (Complex.nonneg_iff.mp (h (x - D x))).1
  rw [hneg, inner_neg_right, Complex.neg_re] at hn
  have hz : x - D x = 0 := (re_inner_self_nonpos (𝕜 := ℂ)).mp (neg_nonneg.mp hn)
  exact (sub_eq_zero.mp hz).symm

end Wormholes

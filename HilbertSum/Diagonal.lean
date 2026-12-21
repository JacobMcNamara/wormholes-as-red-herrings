module

public import HilbertSum.WeakStarLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weak-star continuity of Hilbert sum coefficients

Each summand gives an evaluation on a Banach predual. The product of
the coordinate norms dominates the norm of this evaluation. Hölder's
inequality therefore gives absolute convergence in the predual.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {X Y : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
  (L : ∀ i, StrongDual ℂ E →L[ℂ] (X i →L[ℂ] Y i))
  (hb : ∀ i φ, ‖L i φ‖ ≤ ‖φ‖)
  (hc : ∀ i (x : X i) (y : Y i), Continuous fun φ : WeakDual ℂ E =>
    inner ℂ y (L i (WeakDual.toStrongDual φ) x))

omit [∀ i, InnerProductSpace ℂ (X i)] [∀ i, InnerProductSpace ℂ (Y i)] in
/-- Products of coordinate norms of two square-summable families dominate
summable series, including when the two families have different fibers. -/
theorem summable_of_lp_bound {B : Type*} [NormedAddCommGroup B] [CompleteSpace B]
    (f : I → B) (x : lp X 2) (y : lp Y 2) (h : ∀ i, ‖f i‖ ≤ ‖x i‖ * ‖y i‖) :
    Summable f := by
  have hh : (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  refine Summable.of_norm_bounded (lp.summable_mul hh (lp.toNorm x) (lp.toNorm y)) ?_
  intro i
  change ‖f i‖ ≤ ‖‖x i‖‖ * ‖‖y i‖‖
  simpa only [norm_norm] using h i

include hb hc in
theorem continuous_diagonal_coeff (x : lp X 2) (y : lp Y 2) :
    Continuous fun φ : WeakDual ℂ E =>
      ∑' i, inner ℂ (y i) (L i (WeakDual.toStrongDual φ) (x i)) := by
  let f : I → StrongDual ℂ (StrongDual ℂ E) := fun i =>
    (innerSL ℂ (y i)).comp ((ContinuousLinearMap.apply ℂ (Y i) (x i)).comp (L i))
  have h : ∀ i, ‖f i‖ ≤ ‖x i‖ * ‖y i‖ := by
    intro i
    apply ContinuousLinearMap.opNorm_le_bound (f i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro φ
    change ‖inner ℂ (y i) (L i φ (x i))‖ ≤ _
    calc
      _ ≤ ‖y i‖ * ‖L i φ (x i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y i‖ * (‖φ‖ * ‖x i‖) :=
        mul_le_mul_of_nonneg_left (((L i φ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hb i φ) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ac_rfl
  exact continuous_weakDual_tsum f (summable_of_lp_bound f x y h) (fun i => hc i (x i) (y i))

end HilbertSum

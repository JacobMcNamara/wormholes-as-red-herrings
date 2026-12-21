module

public import Wormholes.HilbertPair
public import Wormholes.AntiunitaryTransport
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Matrix coefficients of a thermofield double

An antiunitary on the second factor reverses the inner product, giving
the Hilbert basis coefficients of the input vector. The scalar series
therefore converges for every bounded operator. When a vector represents
these coefficients, pure-tensor density determines it uniquely.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertPair

variable {E K L ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (p : HilbertPair E K L) (J : E ≃ₗᵢ⋆[ℂ] K)

/-- Testing the thermofield double expansion on a pure tensor recovers
the matrix coefficient of the operator. -/
theorem tfd_pairing (T : E →L[ℂ] E) (e : HilbertBasis ι ℂ E) (x y : E) :
    HasSum (fun i => inner ℂ (p.pure y (J x)) (p.pure (T (e i)) (J (e i))))
      (inner ℂ y (T x)) := by
  refine ((e.hasSum_repr x).mapL ((innerSL ℂ y).comp T)).congr_fun ?_
  intro i
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, e.repr_apply_apply,
    map_smul, inner_smul_right, p.pure_inner, antiunitary_inner_map, mul_comm]

/-- Tests against the pure tensors with conjugate second input separate vectors. -/
theorem tfd_ext {z w : L}
    (h : ∀ x y, inner ℂ (p.pure y (J x)) z = inner ℂ (p.pure y (J x)) w) : z = w := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr p.pure_dense).eq_of_inner_right ℂ
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, k, rfl⟩ := hv
    obtain ⟨x, rfl⟩ := J.surjective k
    exact h x y
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul _ _ _ ha => rw [inner_smul_left, inner_smul_left, ha]

end Wormholes.HilbertPair

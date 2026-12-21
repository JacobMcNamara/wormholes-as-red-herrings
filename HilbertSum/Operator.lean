module

public import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Coordinatewise bounded operators on Hilbert direct sums

A uniformly bounded family of operators acts continuously on the
Hilbert sum. Composition and adjoints are computed coordinatewise.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {ι : Type*} {E targetSpaces : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]

omit [∀ i, InnerProductSpace ℂ (targetSpaces i)] in
/-- A pointwise bound by a nonnegative constant bounds the Hilbert-sum norm. -/
theorem lp_norm_le_of_pointwise_bound (x : lp E 2) (y : lp targetSpaces 2) {M : ℝ}
    (hm : 0 ≤ M) (hb : ∀ i, ‖y i‖ ≤ M * ‖x i‖) : ‖y‖ ≤ M * ‖x‖ := by
  calc
    ‖y‖ ≤ ‖(M : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro i
      simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hm] using hb i
    _ = M * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]

variable (T : ∀ i, E i →L[ℂ] targetSpaces i) (h : ∃ M : ℝ, ∀ i, ‖T i‖ ≤ M)

/-- Mathlib's coordinatewise map, taking an existential uniform bound.
The supremum is nonnegative even when the family is empty. -/
def lpMap : lp E 2 →L[ℂ] lp targetSpaces 2 :=
  lp.mapCLM 2 T (Real.iSup_nonneg fun i => norm_nonneg (T i))
    (fun i => le_ciSup (f := fun j => ‖T j‖) (by
      obtain ⟨M, hM⟩ := h
      exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩) i)

include h in
/-- Uniformly bounded coordinate operators preserve square summability. -/
theorem lpMap_mem (x : lp E 2) : Memℓp (fun i => T i (x i)) 2 :=
  lp.memℓp (lpMap T h x)

@[simp]
theorem lpMap_apply (x : lp E 2) (i : ι) : lpMap T h x i = T i (x i) := rfl

/-- The exact operator norm, including the empty family. -/
theorem lpMap_norm : ‖lpMap T h‖ = ⨆ i, ‖T i‖ := by
  unfold lpMap
  apply lp.norm_mapCLM

/-- Any common nonnegative operator bound also bounds the induced operator. -/
theorem lpMap_norm_le {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, ‖T i‖ ≤ M) :
    ‖lpMap T h‖ ≤ M :=
  (lpMap_norm T h).trans_le (Real.iSup_le hb hm)

@[simp]
theorem lpMap_single [DecidableEq ι] (i : ι) (x : E i) :
    lpMap T h (lp.single 2 i x) = lp.single 2 i (T i x) := by
  unfold lpMap
  apply lp.mapCLM_single

section Composition

variable {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  (U : ∀ i, targetSpaces i →L[ℂ] F i) (hU : ∃ M : ℝ, ∀ i, ‖U i‖ ≤ M)

include h hU in
/-- The coordinate composites are uniformly bounded. -/
theorem lpMap_comp_bound : ∃ M : ℝ, ∀ i, ‖(U i).comp (T i)‖ ≤ M := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨N,hN⟩ := hU
  refine ⟨max N 0 * max M 0, fun i => ?_⟩
  exact (ContinuousLinearMap.opNorm_comp_le (U i) (T i)).trans
    (mul_le_mul ((hN i).trans (le_max_left _ _)) ((hM i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

/-- Coordinatewise application commutes with composition. -/
theorem lpMap_comp :
    lpMap (fun i => (U i).comp (T i)) (lpMap_comp_bound T h U hU) =
      (lpMap U hU).comp (lpMap T h) := by
  unfold lpMap
  apply lp.mapCLM_comp

end Composition

section Adjoint

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (targetSpaces i)]

include h in
/-- Taking coordinate adjoints preserves the uniform bound. -/
theorem lpMap_adjoint_bound : ∃ M : ℝ, ∀ i, ‖(T i).adjoint‖ ≤ M := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M, fun i => ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hM i

/-- The adjoint on the Hilbert sum is the family of coordinate adjoints. -/
theorem lpMap_adjoint :
    (lpMap T h).adjoint = lpMap (fun i => (T i).adjoint) (lpMap_adjoint_bound T h) := by
  unfold lpMap
  apply lp.adjoint_mapCLM

end Adjoint
end HilbertSum

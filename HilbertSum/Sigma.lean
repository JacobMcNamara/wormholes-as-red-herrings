module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Flattening dependent Hilbert sums

The Hilbert sum of Hilbert sums is canonically unitarily equivalent to the
Hilbert sum over the dependent sigma index. No finiteness or countability
assumption on either index is needed. The construction already works for
normed complex vector spaces without completeness.
-/

@[expose] public noncomputable section

namespace HilbertSum

private theorem lpSigma_norm_sq {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x

private theorem lpSigma_summable {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    Summable (fun a => ‖x a‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)

variable {ι : Type*} {κ : ι → Type*} (V : (Σ i, κ i) → Type*)
  [∀ a, NormedAddCommGroup (V a)]

/-- Flattening preserves square summability. -/
theorem lpSigma_flat_mem (x : lp (fun i => lp (fun j : κ i => V ⟨i,j⟩) 2) 2) :
    Memℓp (fun a : Σ i, κ i => x a.1 a.2) 2 := by
  apply memℓp_gen
  have hs : Summable (fun a : Σ i, κ i => ‖x a.1 a.2‖ ^ 2) := by
    apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => lpSigma_summable (x i), ?_⟩
    simpa only [← lpSigma_norm_sq] using lpSigma_summable x
  simpa using hs

/-- Each row of a square-summable sigma family is square summable. -/
theorem lpSigma_row_mem (x : lp V 2) (i : ι) :
    Memℓp (fun j : κ i => x ⟨i,j⟩) 2 := by
  apply memℓp_gen
  have hs := (summable_sigma_of_nonneg (fun a => sq_nonneg ‖x a‖)).mp
    (lpSigma_summable x)
  simpa using hs.1 i

/-- Grouping a square-summable sigma family into rows is square summable. -/
theorem lpSigma_group_mem (x : lp V 2) :
    Memℓp (fun i => (⟨fun j : κ i => x ⟨i,j⟩, lpSigma_row_mem V x i⟩ :
      lp (fun j : κ i => V ⟨i,j⟩) 2)) 2 := by
  apply memℓp_gen
  have hs := (summable_sigma_of_nonneg (fun a => sq_nonneg ‖x a‖)).mp
    (lpSigma_summable x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lpSigma_norm_sq] using hs.2

variable [∀ a, NormedSpace ℂ (V a)]

/-- Flatten a dependent Hilbert sum. This changes only the grouping
of the coordinates into the outer and inner sums. -/
def lpSigma :
    lp (fun i => lp (fun j : κ i => V ⟨i,j⟩) 2) 2 ≃ₗᵢ[ℂ] lp V 2 where
  toFun x := ⟨fun a => x a.1 a.2, lpSigma_flat_mem V x⟩
  invFun x := ⟨fun i => ⟨fun j => x ⟨i,j⟩, lpSigma_row_mem V x i⟩,
    lpSigma_group_mem V x⟩
  left_inv x := lp.ext (funext fun i => lp.ext rfl)
  right_inv x := lp.ext rfl
  map_add' x y := lp.ext rfl
  map_smul' c x := lp.ext rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lpSigma_norm_sq, lpSigma_norm_sq]
    change (∑' a : Σ i, κ i, ‖x a.1 a.2‖ ^ 2) = ∑' i, ‖x i‖ ^ 2
    rw [(lpSigma_summable (⟨fun a => x a.1 a.2, lpSigma_flat_mem V x⟩ : lp V 2)).tsum_sigma]
    exact tsum_congr (fun i => (lpSigma_norm_sq (x i)).symm)

@[simp]
theorem lpSigma_apply (x : lp (fun i => lp (fun j : κ i => V ⟨i,j⟩) 2) 2)
    (a : Σ i, κ i) : lpSigma V x a = x a.1 a.2 := rfl

@[simp]
theorem lpSigma_symm_apply (x : lp V 2) (i : ι) (j : κ i) :
    (lpSigma V).symm x i j = x ⟨i,j⟩ := rfl

end HilbertSum

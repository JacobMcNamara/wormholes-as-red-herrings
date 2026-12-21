module

import HilbertSum

/-!
# Hilbert sums with arbitrary index types

Take the adjoint of a diagonal operator at a single coordinate, and
flatten square-summable rows. In the empty case even a negative number
bounds all summands, while the operator norm is zero.
-/

open HilbertSum

example {ι : Type*} [DecidableEq ι] (T : ι → ℂ →L[ℂ] ℂ)
    (h : ∃ M : ℝ, ∀ i, ‖T i‖ ≤ M) (j : ι) (z : ℂ) :
    (lpMap T h).adjoint (lp.single 2 j z) = lp.single 2 j ((T j).adjoint z) := by
  rw [lpMap_adjoint, lpMap_single]

example {ι : Type*} {κ : ι → Type*}
    (x : lp (fun i => lp (fun _ : κ i => ℂ) 2) 2) :
    ‖(lpSigma (fun _ : Σ i, κ i => ℂ)) x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map _ _

example (T : Empty → ℂ →L[ℂ] ℂ) :
    ‖lpMap T ⟨-1, fun i => i.elim⟩‖ = 0 := by
  rw [lpMap_norm, Real.iSup_of_isEmpty]

/-!
## Orthogonal subfamilies

If each component of a vector is orthogonal to the corresponding remainder,
Pythagoras applies to any subfamily. Its sum need not equal the original vector.
-/

example {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ι → H) (z : H) (ho : ∀ i j, i ≠ j → inner ℂ (q i) (q j) = 0)
    (hz : ∀ i, inner ℂ (q i) (z - q i) = 0) (s : Set ι) :
    HasSum (fun i : s => ‖q i‖ ^ 2) (‖∑' i : s, q i‖ ^ 2) := by
  have hs (i j : s) (h : i ≠ j) := ho i j (fun e => h (Subtype.ext e))
  have hq := summable_of_orthogonal_components (fun i : s => q i) z hs
    (fun i => sub_eq_zero.mp (by rw [← inner_sub_right, hz]))
  exact hasSum_norm_sq_of_orthogonal _ _ hs hq.hasSum

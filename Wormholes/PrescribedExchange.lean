module
public import Wormholes.PairSymmetry

/-!
# Prescribing a row of exchange-compatible unitaries

A chosen row determines the corresponding column by transport through the
exchange maps. Only its diagonal entry needs an additional compatibility law.
-/
@[expose] public noncomputable section
namespace Wormholes

/-- Replace one row of an exchange-compatible family by prescribed unitaries,
transporting the matching column and keeping the other entries unchanged. -/
theorem prescribe_exchange_unitaries {I : Type*} (E F : I → I → Type*)
    [∀ i j, NormedAddCommGroup (E i j)] [∀ i j, InnerProductSpace ℂ (E i j)]
    [∀ i j, NormedAddCommGroup (F i j)] [∀ i j, InnerProductSpace ℂ (F i j)]
    (u : ∀ i j, E i j ≃ₗᵢ[ℂ] E j i) (v : ∀ i j, F i j ≃ₗᵢ[ℂ] F j i)
    (hu : ∀ i j x, u j i (u i j x) = x) (hv : ∀ i j x, v j i (v i j x) = x)
    (d : ∀ i j, E i j ≃ₗᵢ[ℂ] F i j)
    (hd : ∀ i j x, v i j (d i j x) = d j i (u i j x))
    (a : I) (D : ∀ j, E a j ≃ₗᵢ[ℂ] F a j)
    (hD : ∀ x, v a a (D a x) = D a (u a a x)) :
    ∃ T : ∀ i j, E i j ≃ₗᵢ[ℂ] F i j,
      (∀ i j x, v i j (T i j x) = T j i (u i j x)) ∧ ∀ j, T a j = D j := by
  classical
  let T (i j : I) : E i j ≃ₗᵢ[ℂ] F i j :=
    if hi : i = a then by subst i; exact D j
    else if hj : j = a then by subst j; exact (u i a).trans ((D i).trans (v a i))
    else d i j
  refine ⟨T, ?_, ?_⟩
  · intro i j x
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simpa only [T, dite_eq_left rfl] using hD x
      · simp only [T, dite_eq_left rfl, dite_eq_right hj, dite_true,
          LinearIsometryEquiv.trans_apply, hu]
    · by_cases hj : j = a
      · subst j
        simp only [T, dite_eq_left rfl, dite_eq_right hi, dite_true,
          LinearIsometryEquiv.trans_apply, hv]
      · simpa only [T, dite_eq_right hi, dite_eq_right hj] using hd i j x
  · intro j
    simp only [T, dite_eq_left rfl]

end Wormholes

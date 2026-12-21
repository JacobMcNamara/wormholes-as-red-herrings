module

public import Wormholes.CoordinateUnitary
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Choosing exchange-compatible unitaries on all ordered pairs

Only diagonal pairs require a conjugacy theorem. For distinct inputs,
choose the unitary in one direction and transport it through both flips
in the reverse direction.
-/

@[expose] public noncomputable section
namespace Wormholes

theorem choose_exchange_unitaries {I : Type*} (E F : I → I → Type*)
    [∀ i j, NormedAddCommGroup (E i j)] [∀ i j, InnerProductSpace ℂ (E i j)]
    [∀ i j, NormedAddCommGroup (F i j)] [∀ i j, InnerProductSpace ℂ (F i j)]
    (u : ∀ i j, E i j ≃ₗᵢ[ℂ] E j i) (v : ∀ i j, F i j ≃ₗᵢ[ℂ] F j i)
    (hu : ∀ i j x, u j i (u i j x) = x) (hv : ∀ i j x, v j i (v i j x) = x)
    (d : ∀ i j, E i j ≃ₗᵢ[ℂ] F i j)
    (diag : ∀ i, ∃ T : E i i ≃ₗᵢ[ℂ] F i i, ∀ x, v i i (T x) = T (u i i x)) :
    ∃ T : ∀ i j, E i j ≃ₗᵢ[ℂ] F i j, ∀ i j x, v i j (T i j x) = T j i (u i j x) := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  choose D hD using diag
  let T (i j : I) : E i j ≃ₗᵢ[ℂ] F i j :=
    if h : i = j then by subst j; exact D i
    else if i < j then d i j else (u i j).trans ((d j i).trans (v j i))
  refine ⟨T, fun i j x => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · simp only [T, dite_eq_right h.ne, dite_eq_right h.ne', ite_eq_left h, ite_eq_right (not_lt.mpr h.le),
      LinearIsometryEquiv.trans_apply, hu]
  · subst j
    simpa only [T, dite_eq_left rfl] using hD i x
  · simp only [T, dite_eq_right h.ne, dite_eq_right h.ne', ite_eq_left h, ite_eq_right (not_lt.mpr h.le),
      LinearIsometryEquiv.trans_apply, hv]

end Wormholes

module

public import HilbertSum.Operator

/-!
# The uniform norm of a rectangular family

Realize a bounded family by its diagonal action on the Hilbert sum. This
is an isometry even for empty families. Consequently the rectangular
C*-identity follows from the ordinary Hilbert space one. The statements
take a family with prescribed coordinates, so they also apply to subspaces
closed under composition and adjoints.
-/

@[expose] public noncomputable section

namespace WStar

open scoped ENNReal

/-- Uniformly bounded families of operators, possibly between different fibers. -/
abbrev OperatorFamily {I : Type*} (H K : I → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] :=
  lp (fun i => H i →L[ℂ] K i) ∞

namespace OperatorFamily

variable {I : Type*} {H K L : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]

/-- The block diagonal operator with the given entries. -/
def diagonal (T : OperatorFamily H K) : lp H 2 →L[ℂ] lp K 2 :=
  HilbertSum.lpMap T ⟨‖T‖, lp.norm_apply_le_norm ENNReal.top_ne_zero T⟩

theorem norm_diagonal (T : OperatorFamily H K) : ‖diagonal T‖ = ‖T‖ :=
  HilbertSum.lpMap_norm _ _

theorem norm_comp_le (T : OperatorFamily H K) (U : OperatorFamily K L)
    (V : OperatorFamily H L) (h : ∀ i, V i = (U i).comp (T i)) :
    ‖V‖ ≤ ‖U‖ * ‖T‖ := by
  apply lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero U i)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero T i) (norm_nonneg _) (norm_nonneg _))

variable [∀ i, CompleteSpace (H i)] [∀ i, CompleteSpace (K i)]

theorem norm_adjoint (T : OperatorFamily H K) (U : OperatorFamily K H)
    (h : ∀ i, U i = (T i).adjoint) : ‖U‖ = ‖T‖ := by
  change (⨆ i, ‖U i‖) = ⨆ i, ‖T i‖
  simp only [h, ContinuousLinearMap.adjoint.norm_map]

/-- The C*-identity for the uniform norm, with no nonemptiness hypothesis. -/
theorem norm_adjoint_comp_self (T : OperatorFamily H K) (V : OperatorFamily H H)
    (h : ∀ i, V i = (T i).adjoint.comp (T i)) : ‖V‖ = ‖T‖ ^ 2 := by
  have he : diagonal V = (diagonal T).adjoint.comp (diagonal T) := by
    unfold diagonal
    rw [HilbertSum.lpMap_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp only [HilbertSum.lpMap_apply, ContinuousLinearMap.comp_apply, h]
  rw [← norm_diagonal V, he, ContinuousLinearMap.norm_adjoint_comp_self, norm_diagonal, pow_two]

end OperatorFamily
end WStar

module

public import Wormholes.LpOperator

/-!
# Coordinatewise operators in unitary decompositions

Two unitary identifications with Hilbert sums transport a uniformly
bounded family of operators to the original spaces. Its adjoint acts
in the reverse coordinates by the family of adjoints.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {ι E D : Type*} {V W : ι → Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
  (e : E ≃ₗᵢ[ℂ] lp V 2) (d : D ≃ₗᵢ[ℂ] lp W 2)
  (f : ∀ i, V i →L[ℂ] W i) {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M)

/-- Apply the operator family in the coordinates supplied by e and d. -/
def groupedOp : E →L[ℂ] D :=
  d.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpMap f ⟨M, h⟩).comp e.toContinuousLinearEquiv.toContinuousLinearMap)

theorem groupedOp_coordinates (x : E) :
    d (groupedOp e d f h x) = lpMap f ⟨M, h⟩ (e x) :=
  d.apply_symm_apply _

@[simp] theorem groupedOp_apply (x : E) (i : ι) :
    d (groupedOp e d f h x) i = f i (e x i) := by
  rw [groupedOp_coordinates, lpMap_apply]

theorem groupedOp_norm_le (hm : 0 ≤ M) : ‖groupedOp e d f h‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  rw [← d.norm_map, groupedOp_coordinates, ← e.norm_map x]
  exact ((lpMap f ⟨M, h⟩).le_opNorm (e x)).trans
    (mul_le_mul_of_nonneg_right (lpMap_norm_le f ⟨M, h⟩ hm h) (norm_nonneg _))

variable [CompleteSpace E] [CompleteSpace D]
  [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (W i)]

theorem groupedOp_adjoint_coordinates (y : D) :
    e ((groupedOp e d f h).adjoint y) = (lpMap f ⟨M, h⟩).adjoint (d y) := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ← d.inner_map_map y, groupedOp_coordinates, ContinuousLinearMap.adjoint_inner_left]

@[simp] theorem groupedOp_adjoint_apply (y : D) (i : ι) :
    e ((groupedOp e d f h).adjoint y) i = (f i).adjoint (d y i) := by
  rw [groupedOp_adjoint_coordinates, lpMap_adjoint, lpMap_apply]

end Wormholes

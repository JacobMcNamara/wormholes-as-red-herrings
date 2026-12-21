module

public import Wormholes.UniversalThermalTrace
public import Wormholes.BUCylinderFactorization

/-!
# The universal thermal bound and its equality criterion

For β > 0 the difference in the bound is the squared norm of the
part of |C_B(β/2)⟩ orthogonal to the image of disjoint union.
Equality for a single β > 0 detects surjectivity for this pair.
-/

@[expose] public noncomputable section

namespace Wormholes

section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (u : E →ₗᵢ[ℂ] H) (x : H)

/-- The complement of the image of an isometry contributes exactly
the loss of squared norm under the adjoint. -/
theorem adjoint_norm_sq_gap :
    ‖x‖ ^ 2 - ‖u.toContinuousLinearMap.adjoint x‖ ^ 2 =
      ‖x - u (u.toContinuousLinearMap.adjoint x)‖ ^ 2 := by
  have h := u.toContinuousLinearMap.adjoint_inner_left (u.toContinuousLinearMap.adjoint x) x
  change inner ℂ _ _ = inner ℂ x (u (u.toContinuousLinearMap.adjoint x)) at h
  rw [norm_sub_sq (𝕜 := ℂ), ← h, inner_self_eq_norm_sq, u.norm_map]
  ring

theorem adjoint_norm_sq_eq_iff :
    ‖u.toContinuousLinearMap.adjoint x‖ ^ 2 = ‖x‖ ^ 2 ↔ x ∈ Set.range u := by
  constructor
  · intro h
    have hg := adjoint_norm_sq_gap u x
    rw [h, sub_self, eq_comm, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hg
    exact ⟨_,hg.symm⟩
  · rintro ⟨y,rfl⟩
    have h : u.toContinuousLinearMap.adjoint (u y) = y :=
      DFunLike.congr_fun u.adjoint_comp_self y
    rw [h, u.norm_map]

end

namespace TracePairingData

open CBU BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (spatial :
    bordisms.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

theorem universalTrace_gap (A : Obj) {β : ℝ} (hβ : 0 < β) :
    (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β))).re - universalTrace spatial
      partitionFunction traceFolds cylinders A β =
      ‖bordisms.ket partitionFunction (cylinders.cyl A (β/2)) - throughEmpty spatial partitionFunction
        traceFolds A A
        ((throughEmpty spatial partitionFunction traceFolds A A).toContinuousLinearMap.adjoint
          (bordisms.ket partitionFunction (cylinders.cyl A (β/2))))‖ ^ 2 := by
  rw [closed_cylinder_norm_sq partitionFunction cylinders A hβ, Complex.ofReal_re]
  exact adjoint_norm_sq_gap _ _

theorem universalTrace_le (A : Obj) {β : ℝ} (hβ : 0 < β) :
    universalTrace spatial partitionFunction traceFolds cylinders A β ≤
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β))).re := by
  rw [← sub_nonneg, universalTrace_gap spatial partitionFunction traceFolds cylinders A hβ]
  exact sq_nonneg _

variable {spatial cylinders} {disjointUnion : bordisms.TensorData} {kets : KetBordisms spatial disjointUnion
  cylinders} {boundaryOps : BoundaryOps kets}
  (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (unitorLaws :
    boundaryOps.UnitorLaws)

include unitorLaws in
theorem universalTrace_eq_iff (A : Obj) {β : ℝ} (hβ : 0 < β) :
    universalTrace spatial partitionFunction traceFolds cylinders A β =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β))).re ↔
      Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction A (kets.bar A)) := by
  rw [closed_cylinder_norm_sq partitionFunction cylinders A hβ, Complex.ofReal_re, universalTrace,
    adjoint_norm_sq_eq_iff, cylinder_factorization_iff partitionFunction traceFolds gluing ketBoundaryIsos
      unitorLaws A (half_pos hβ)]

include unitorLaws in
theorem universalTrace_eq_amplitude_iff (A : Obj) {β : ℝ} (hβ : 0 < β) :
    (universalTrace spatial partitionFunction traceFolds cylinders A β : ℂ) = partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β)) ↔
      Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction A (kets.bar A)) := by
  rw [← universalTrace_eq_iff partitionFunction traceFolds gluing ketBoundaryIsos unitorLaws A hβ, closed_cylinder_norm_sq partitionFunction cylinders A hβ,
    Complex.ofReal_re, Complex.ofReal_inj]

include unitorLaws in
/-- Proposition B.12. The bound and its equality criterion apply to the
ordinary Hilbert space trace, computed in any orthonormal basis. -/
theorem universal_thermal_bound (A : Obj) {ι : Type*} (e : HilbertBasis ι ℂ (partitionFunction.kernel A).Hilbert)
    {β : ℝ} (hβ : 0 < β) :
    ∃ t : ℝ, HasSum (fun i => inner ℂ (e i) (spatial.action partitionFunction traceFolds (cylinders.cyl A β)
      (e i))) (t : ℂ) ∧
      t ≤ (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β))).re ∧
      ((t : ℂ) = partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β)) ↔
        Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction A (kets.bar A))) :=
  ⟨_, universalTrace_hasSum spatial partitionFunction traceFolds cylinders A e hβ,
    universalTrace_le spatial partitionFunction traceFolds cylinders A hβ,
    universalTrace_eq_amplitude_iff partitionFunction traceFolds gluing ketBoundaryIsos unitorLaws A hβ⟩

end TracePairingData
end Wormholes

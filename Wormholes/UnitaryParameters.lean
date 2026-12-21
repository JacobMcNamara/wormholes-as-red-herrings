module

public import Mathlib

/-!
# Compact parameter spaces of finite-dimensional unitaries

Unitary equivalences are viewed as bounded linear operators with their
operator norm topology. When the dimensions agree they are exactly the
norm-preserving operators; when the dimensions differ the parameter set
is empty. Both cases give compactness, including zero-dimensional spaces.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v

variable (E : Type u) (F : Type v)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Unitary equivalences, regarded as bounded linear operators. -/
def unitaryParameters : Set (E →L[ℂ] F) :=
  Set.range (fun u : E ≃ₗᵢ[ℂ] F => u.toContinuousLinearEquiv.toContinuousLinearMap)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- In equal finite dimensions, preservation of norm also gives surjectivity. -/
theorem mem_unitaryParameters_iff (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (T : E →L[ℂ] F) : T ∈ unitaryParameters E F ↔ ∀ x, ‖T x‖ = ‖x‖ := by
  constructor
  · rintro ⟨u, rfl⟩ x
    exact u.norm_map x
  · intro hT
    let e : E →ₗᵢ[ℂ] F := ⟨T.toLinearMap, hT⟩
    have he : Function.Surjective e :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp e.injective
    refine ⟨LinearIsometryEquiv.ofSurjective e he, ?_⟩
    ext x
    rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- Unequal dimensions admit no unitary equivalence. -/
theorem unitaryParameters_eq_empty_of_finrank_ne
    (hdim : Module.finrank ℂ E ≠ Module.finrank ℂ F) :
    unitaryParameters E F = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro T ⟨u, rfl⟩
  exact hdim u.toLinearEquiv.finrank_eq

/-- The parameter set of finite-dimensional unitary equivalences is compact
in the operator norm topology. No equality of dimensions is assumed. -/
theorem isCompact_unitaryParameters : IsCompact (unitaryParameters E F) := by
  by_cases hdim : Module.finrank ℂ E = Module.finrank ℂ F
  · have hclosed : IsClosed (unitaryParameters E F) := by
      have hset : unitaryParameters E F =
          ⋂ x : E, {T : E →L[ℂ] F | ‖T x‖ = ‖x‖} := by
        ext T
        simp only [mem_unitaryParameters_iff E F hdim, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hset]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    apply (isCompact_closedBall (0 : E →L[ℂ] F) 1).of_isClosed_subset hclosed
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    apply T.opNorm_le_bound zero_le_one
    intro x
    rw [(mem_unitaryParameters_iff E F hdim T).mp hT x, one_mul]
  · rw [unitaryParameters_eq_empty_of_finrank_ne E F hdim]
    exact isCompact_empty

instance compactSpace_unitaryParameters : CompactSpace (unitaryParameters E F) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryParameters E F)

end Wormholes

module

public import HilbertSum.Nuclear
public import Wormholes.UniversalThermalTrace

/-!
# The nuclear trace in the universal representation

The trace on the preparation space is the nuclear trace of its heat
operator, independently of the later comparison with a full theory.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open TauCeti

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (spatial :
    bordisms.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)
  {A B : Obj}

/-- The diagonal sum of a cylinder is Tau Ceti's trace on nuclear maps. -/
theorem universalTrace_nuclear (A : Obj) {β : ℝ} (hβ : 0 < β) :
    ∃ h : spatial.action partitionFunction traceFolds (cylinders.cyl A β) ∈ nuclearOperators ℂ (partitionFunction.kernel
      A).Hilbert (partitionFunction.kernel A).Hilbert,
      HilbertSum.nuclearTrace h = (universalTrace spatial partitionFunction traceFolds cylinders A β : ℂ) := by
  obtain ⟨I,e,_⟩ := exists_hilbertBasis ℂ (partitionFunction.kernel A).Hilbert
  let b : HilbertBasis I ℂ (bordisms.HSHom partitionFunction spatial.empty A) :=
    ⟨(spatial.preparationUnitary partitionFunction A).trans e.repr⟩
  let T := spatial.action partitionFunction traceFolds (cylinders.cyl A (β/2))
  have hs : HasSum (fun i => ‖T (e i)‖ ^ 2) (universalTrace spatial partitionFunction traceFolds cylinders A β) := by
    refine (preparation_norm_sq_hasSum spatial partitionFunction traceFolds (bordisms.ket partitionFunction (cylinders.cyl A
      (β/2))) b).congr_fun fun i => ?_
    unfold T
    rw [spatial.action_apply, LinearIsometryEquiv.norm_map]
    rfl
  have he : spatial.action partitionFunction traceFolds (cylinders.cyl A β) = T.comp T.adjoint := by
    unfold T
    rw [spatial.action_adjoint, cylinders.self A _ (half_pos hβ),
      ← spatial.action_cylinder_add partitionFunction traceFolds cylinders A (half_pos hβ) (half_pos hβ), add_halves]
  obtain ⟨hn,h⟩ := HilbertSum.trace_of_comp_adjoint e T T hs.summable hs.summable he
  refine ⟨hn,h.unique ((hs.mapL Complex.ofRealCLM).congr_fun fun i => ?_)⟩
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rfl

include cylinders in
/-- Every bordism acts by a trace-class map on the preparation spaces. -/
theorem action_nuclear (f : bordisms.Hom A B) :
    spatial.action partitionFunction traceFolds f ∈ nuclearOperators ℂ (partitionFunction.kernel A).Hilbert
      (partitionFunction.kernel B).Hilbert := by
  obtain ⟨s,hs,g,rfl⟩ := cylinders.cut f
  rw [spatial.action_comp]
  exact comp_right_mem_nuclearOperators (universalTrace_nuclear spatial partitionFunction traceFolds cylinders
    B hs).choose _

end Wormholes.TracePairingData

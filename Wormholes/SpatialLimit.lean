module

public import Wormholes.Cylinders
public import Wormholes.SpatialAction

/-!
# The dagger, non-degeneracy and the space at ∅

In the universal construction the operators of bordisms preserve
adjoints. The strong limit C_B(β) → id on ℋ_B as β ↓ 0 follows
from the corresponding limit on the spaces for two boundaries.
The Hilbert space ℋ_∅ is canonically isomorphic to ℂ. These results
do not assert factorization for disjoint unions.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.SpatialData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) {A B : Obj}

/-- Geometric adjoints act as Hilbert-space adjoints on universal spatial states. -/
theorem action_dagger (f : bordisms.Hom A B) :
    spatial.action partitionFunction traceFolds (bordisms.dag f) =
      (spatial.action partitionFunction traceFolds f).adjoint := by
  apply ContinuousLinearMap.ext_on (partitionFunction.kernel B).dense_span_ket
  rintro _ ⟨N, rfl⟩
  apply (partitionFunction.kernel A).ext_of_inner_ket
  intro M
  rw [spatial.action_ket, ContinuousLinearMap.adjoint_inner_right, spatial.action_ket,
    PositiveKernel.inner_ket, PositiveKernel.inner_ket, partitionFunction.kernel_value,
      partitionFunction.kernel_value,
    spatial.overlap_eq_gram, spatial.overlap_eq_gram]
  simp only [actFilling, Equiv.symm_apply_apply, bordisms.tracePairing_left]

/-- The equivalent orientation is convenient when simplifying adjoints. -/
theorem action_adjoint (f : bordisms.Hom A B) :
    (spatial.action partitionFunction traceFolds f).adjoint = spatial.action partitionFunction traceFolds
      (bordisms.dag f) :=
  (spatial.action_dagger partitionFunction traceFolds f).symm

/-- Strong non-degeneracy of the universal spatial action follows from the
proved regular cylinder limits, including for arbitrary completed states. -/
theorem action_cylinder_strong (collar : bordisms.CylinderSemigroup) (B : Obj)
    (x : (partitionFunction.kernel B).Hilbert) :
    Tendsto (fun t => spatial.action partitionFunction traceFolds (collar.cyl B t) x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h := (spatial.preparationUnitary partitionFunction B).continuous.continuousAt.tendsto.comp
    (left_cylinder_strong partitionFunction traceFolds collar spatial.empty B ((spatial.preparationUnitary
      partitionFunction B).symm x))
  simp only [spatial.action_apply]
  simpa only [left, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h

/-- Positive cylinder operators remain self-adjoint after spatial transport. -/
theorem action_cylinder_selfAdjoint (collar : bordisms.CylinderSemigroup) (B : Obj)
    {t : ℝ} (ht : 0 < t) : IsSelfAdjoint (spatial.action partitionFunction traceFolds (collar.cyl B t)) := by
  change (spatial.action partitionFunction traceFolds (collar.cyl B t)).adjoint =
    spatial.action partitionFunction traceFolds (collar.cyl B t)
  rw [spatial.action_adjoint, collar.self B t ht]

/-- The cylinder operators obey the semigroup law (3.22) for positive parameters. -/
theorem action_cylinder_add (collar : bordisms.CylinderSemigroup) (B : Obj)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    spatial.action partitionFunction traceFolds (collar.cyl B (s + t)) =
      (spatial.action partitionFunction traceFolds (collar.cyl B s)).comp (spatial.action partitionFunction
        traceFolds (collar.cyl B t)) := by
  rw [collar.add B s t hs ht, spatial.action_comp]

/-- Identify fillings of the empty boundary with closed-manifold labels. -/
def closedFillingEquiv : reflection.Filling spatial.empty ≃ Closed :=
  (spatial.prepare spatial.empty).symm.trans spatial.closed

omit [TopologicalSpace Closed] in
/-- The empty-boundary overlap is exactly conjugate disjoint union. -/
theorem closedFilling_overlap (M N : reflection.Filling spatial.empty) :
    reflection.overlap M N = star (spatial.closedFillingEquiv M) * spatial.closedFillingEquiv N := by
  rw [spatial.overlap_eq_gram, spatial.closed_gram]
  rfl

/-- The canonical complex-linear unitary identifying the empty spatial Hilbert space
with `ℂ`, obtained from the factorization of the inner product at ∅. -/
def emptyUnitary : (partitionFunction.kernel spatial.empty).Hilbert ≃ₗᵢ[ℂ] ℂ :=
  partitionFunction.emptyEquiv spatial.empty spatial.closedFillingEquiv spatial.closedFilling_overlap

@[simp]
theorem emptyUnitary_ket (M : reflection.Filling spatial.empty) :
    spatial.emptyUnitary partitionFunction ((partitionFunction.kernel spatial.empty).ket M) =
      partitionFunction.ζ (spatial.closedFillingEquiv M) :=
  partitionFunction.emptyEquiv_ket spatial.empty spatial.closedFillingEquiv spatial.closedFilling_overlap M

@[simp]
theorem emptyUnitary_prepared_ket (f : bordisms.Hom spatial.empty spatial.empty) :
    spatial.emptyUnitary partitionFunction ((partitionFunction.kernel spatial.empty).ket (spatial.prepare
      spatial.empty f)) =
      partitionFunction.ζ (spatial.closed f) := by
  simp only [spatial.emptyUnitary_ket, closedFillingEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- The empty closed manifold prepares the scalar 1. -/
@[simp]
theorem emptyUnitary_empty :
    spatial.emptyUnitary partitionFunction ((partitionFunction.kernel spatial.empty).ket (spatial.prepare
      spatial.empty (spatial.closed.symm 1))) = 1 := by
  simp only [spatial.emptyUnitary_prepared_ket, Equiv.apply_symm_apply, map_one]

/-- Under the identification at ∅, closed-bordism evolution is ordinary
multiplication by its partition-function value. -/
theorem emptyUnitary_action_closed (f : bordisms.Hom spatial.empty spatial.empty)
    (x : (partitionFunction.kernel spatial.empty).Hilbert) :
    spatial.emptyUnitary partitionFunction (spatial.action partitionFunction traceFolds f x) =
      partitionFunction.ζ (spatial.closed f) * spatial.emptyUnitary partitionFunction x := by
  rw [spatial.action_closed]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

end Wormholes.TracePairingData.SpatialData

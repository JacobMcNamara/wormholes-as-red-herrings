module

public import Wormholes.BUTraceRegular
public import Wormholes.BUDensityOfBordisms
public import Wormholes.BUTraceIdentity
public import Wormholes.BUCylinderCriterion

/-!
# The thermal limit detects dualizability
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

open Filter
open scoped Topology

private theorem limit_trace {X : CBU.{w} bordisms partitionFunction traceFolds} {f : ℝ → (X ⟶ X)}
    (h : Tendsto (fun t => presentation.weak (f t)) (𝓝[>] 0)
      (𝓝 (presentation.weak (𝟙 X)))) :
    Tendsto (fun t => positiveTrace cylinders (f t)) (𝓝[>] 0) (𝓝 (dimension cylinders X)) :=
  positiveTrace_tendsto_dimension cylinders (f := f) h

attribute [local irreducible] CBU.instCategory embedding presentation

variable (partitionFunction traceFolds)

/-- The small-circle limit of the partition function, with infinite dimension allowed. -/
theorem thermal_limit (A : Obj) :
    Tendsto (fun t => ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A t))).re)
      (𝓝[>] 0) (𝓝 (dimension cylinders ((canonicalFunctor.{w} partitionFunction traceFolds).obj A))) := by
  refine (limit_trace cylinders (X := boundary.{w} partitionFunction traceFolds A)
    (f := fun t => ofBordism.{w} partitionFunction traceFolds (cylinders.cyl A t))
    (ofBordism_cylinder.{w} partitionFunction traceFolds cylinders A)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positiveTrace_cylinder partitionFunction traceFolds cylinders A ht

theorem thermal_finite_iff (A : Obj) :
    (∃ n : ℝ≥0∞, n ≠ ∞ ∧ Tendsto (fun t => ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace
      (cylinders.cyl A t))).re)
      (𝓝[>] 0) (𝓝 n)) ↔
      IsFiniteDimensional cylinders ((canonicalFunctor.{w} partitionFunction traceFolds).obj A) := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact (tendsto_nhds_unique (thermal_limit.{w} partitionFunction traceFolds cylinders A) h).trans_ne hn
  · exact fun h => ⟨_, h, thermal_limit.{w} partitionFunction traceFolds cylinders A⟩

include traceFolds in
theorem thermal_finite_iff_ket (A : Obj) :
    (∃ n : ℝ≥0∞, n ≠ ∞ ∧ Tendsto (fun t => ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace
      (cylinders.cyl A t))).re)
      (𝓝[>] 0) (𝓝 n)) ↔
      (∃ k, Tendsto (fun t => bordisms.ket partitionFunction (cylinders.cyl A t)) (𝓝[>] 0) (𝓝 k)) := by
  rw [thermal_finite_iff.{0}, cylinderKet_identity_exists_iff.{0}]
  exact congrArg (IsFiniteDimensional cylinders)
    (ofProjector_identity.{0} (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)).symm |>.to_iff

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry :
    boundaryOps.BoundaryGeometry)

theorem thermal_finite_iff_rightDual (A : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (∃ n : ℝ≥0∞, n ≠ ∞ ∧ Tendsto (fun t => ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace
      (cylinders.cyl A t))).re)
      (𝓝[>] 0) (𝓝 n)) ↔
      Nonempty (HasRightDual ((canonicalFunctor.{w} partitionFunction traceFolds).obj A)) :=
  (thermal_finite_iff partitionFunction traceFolds cylinders A).trans (hasRightDual_iff symmetricLaws
    boundaryGeometry _).symm

end Wormholes.TracePairingData.CBU

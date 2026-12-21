module

public import Wormholes.BUFiniteConjugateEquations
public import Wormholes.BUCylinderSums
public import Wormholes.BUCylinderCriterion
public import Wormholes.BUDaggerNormal

/-!
# Coevaluation and the adjoint of evaluation as cylinder limits

For a Hilbert–Schmidt projection we may compress the geometric
cylinder at both ends. A finite decomposition gives another family
with the same limit. The two families need not agree for positive
parameters.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

open Filter
open scoped Topology

theorem tendsto_dagger {v : ℝ → (X ⟶ Y)} {f : X ⟶ Y}
    (h : Tendsto v (𝓝[>] 0) (𝓝 f)) :
    Tendsto (fun s => dagger (v s)) (𝓝[>] 0) (𝓝 (dagger f)) :=
  ((daggerIsometry X Y).continuous.tendsto f).comp h

variable (hx : IsFiniteDimensional cylinders X) (d : SectorResolution X) [Fintype d.occurrences]

theorem coevCylinderSum_limit :
    Tendsto (d.coevCylinderSum symmetricLaws unitorLaws) (𝓝[>] 0) (𝓝 (finiteCoev symmetricLaws unitorLaws
      hx)) := by
  rw [finiteCoev_eq symmetricLaws unitorLaws hx d]
  exact d.coevCylinderSum_tendsto symmetricLaws unitorLaws

theorem evAdjointCylinderSum_limit :
    Tendsto (d.evAdjointCylinderSum symmetricLaws unitorLaws twistLaws) (𝓝[>] 0)
      (𝓝 (finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx)) := by
  rw [finiteEvAdjoint_eq symmetricLaws unitorLaws twistLaws hx d]
  exact d.evAdjointCylinderSum_tendsto symmetricLaws unitorLaws twistLaws

variable (a : A.HSProjector) (ha : IsFiniteDimensional cylinders (ofProjector.{w} A))

theorem finiteCoev_geometric :
    finiteCoev symmetricLaws unitorLaws ha = barCoev symmetricLaws unitorLaws a := by
  let _ := finiteOccurrences ha
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_geometric symmetricLaws unitorLaws a _

theorem finiteEvAdjoint_geometric :
    finiteEvAdjoint symmetricLaws unitorLaws twistLaws ha = barEvAdjoint symmetricLaws unitorLaws twistLaws
      a := by
  let _ := finiteOccurrences ha
  unfold finiteEvAdjoint
  exact SectorResolution.resolvedEvAdjoint_geometric symmetricLaws unitorLaws twistLaws a _

theorem coevaluationCylinder_limit :
    Tendsto (coevaluationCylinder symmetricLaws unitorLaws a) (𝓝[>] 0)
      (𝓝 (finiteCoev symmetricLaws unitorLaws ha)) := by
  rw [finiteCoev_geometric symmetricLaws unitorLaws a]
  exact coevaluationCylinder_tendsto symmetricLaws unitorLaws a

theorem evaluationAdjointCylinder_limit :
    Tendsto (evaluationAdjointCylinder symmetricLaws unitorLaws twistLaws a) (𝓝[>] 0)
      (𝓝 (finiteEvAdjoint symmetricLaws unitorLaws twistLaws ha)) := by
  rw [finiteEvAdjoint_geometric symmetricLaws unitorLaws twistLaws a]
  exact evaluationAdjointCylinder_tendsto symmetricLaws unitorLaws twistLaws a

end Wormholes.TracePairingData.CBU

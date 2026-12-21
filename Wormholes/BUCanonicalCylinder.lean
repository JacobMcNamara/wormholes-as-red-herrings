module

public import Wormholes.BUCanonicalPair
public import Wormholes.BUFiniteCylinder

/-!
# The cylinder limits giving coev_X and ev_X (8.9)

For X the image of a Hilbert–Schmidt projector, the cylinder ket
restricted to X tends to coev_X as β ↓ 0. Exchanging its two
outputs and inserting the twist gives the limit ev_X†. Taking
adjoints gives the corresponding limits for ev_X and coev_X†.
These are the two pairings obtained by summing over simple objects.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

open Filter
open scoped Topology

namespace SectorResolution

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap
  rightPairing leftPairing imageBarPair barProjectionPair

variable (a : A.HSProjector) (r : SectorResolution (ofProjector.{w} A)) [Fintype r.occurrences]

theorem rightPairing_coevaluation_limit :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    Tendsto (coevaluationCylinder symmetricLaws unitorLaws a) (𝓝[>] 0)
      (𝓝 (r.rightPairing symmetricLaws C unitorLaws twistLaws).coevaluation') := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  rw [r.rightPairing_geometric symmetricLaws C unitorLaws twistLaws a, imageBarPair_coev]
  exact coevaluationCylinder_tendsto symmetricLaws unitorLaws a

theorem rightPairing_evaluation_limit :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    Tendsto (fun s => dagger (evaluationAdjointCylinder symmetricLaws unitorLaws twistLaws a s)) (𝓝[>] 0)
      (𝓝 (r.rightPairing symmetricLaws C unitorLaws twistLaws).evaluation') := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  rw [r.rightPairing_geometric symmetricLaws C unitorLaws twistLaws a, imageBarPair_ev]
  exact tendsto_dagger (evaluationAdjointCylinder_tendsto symmetricLaws unitorLaws twistLaws a)

theorem leftPairing_coevaluation_limit :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    Tendsto (evaluationAdjointCylinder symmetricLaws unitorLaws twistLaws a) (𝓝[>] 0)
      (𝓝 (r.leftPairing symmetricLaws C unitorLaws twistLaws).coevaluation') := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  rw [r.leftPairing_geometric symmetricLaws C unitorLaws twistLaws a, barProjectionPair_coev]
  exact evaluationAdjointCylinder_tendsto symmetricLaws unitorLaws twistLaws a

theorem leftPairing_evaluation_limit :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    Tendsto (fun s => dagger (coevaluationCylinder symmetricLaws unitorLaws a s)) (𝓝[>] 0)
      (𝓝 (r.leftPairing symmetricLaws C unitorLaws twistLaws).evaluation') := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  rw [r.leftPairing_geometric symmetricLaws C unitorLaws twistLaws a, barProjectionPair_ev]
  exact tendsto_dagger (coevaluationCylinder_tendsto symmetricLaws unitorLaws a)

end SectorResolution
end Wormholes.TracePairingData.CBU

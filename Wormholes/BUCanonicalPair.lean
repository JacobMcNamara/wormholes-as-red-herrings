module

public import Wormholes.BUCoevAndEvAdjoint
public import Wormholes.BUFinitePairingMaps

/-!
# Canonicity of the exact pairings

The two full pairing structures, including both triangle identities,
are independent of the decomposition. On a represented projection
they agree with the original geometric pairings.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 180000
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

namespace SectorResolution

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

private theorem pairing_ext {K : Type*} [Category* K] [MonoidalCategory K] {L M : K}
    {p q : ExactPairing L M}
    (hc : p.coevaluation' = q.coevaluation') (he : p.evaluation' = q.evaluation') : p = q := by
  cases p
  cases q
  cases hc
  cases he
  rfl

variable (d e : SectorResolution X) [Fintype d.occurrences] [Fintype e.occurrences]

theorem rightPairing_coev_eq :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (d.rightPairing symmetricLaws C unitorLaws twistLaws).coevaluation' = d.resolvedCoev symmetricLaws
      unitorLaws := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  unfold resolvedCoev
  exact rightPairing_coev symmetricLaws C unitorLaws twistLaws d

theorem rightPairing_ev_eq :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (d.rightPairing symmetricLaws C unitorLaws twistLaws).evaluation' = dagger (d.resolvedEvAdjoint
      symmetricLaws unitorLaws twistLaws) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  unfold resolvedEvAdjoint
  exact rightPairing_ev symmetricLaws C unitorLaws twistLaws d

theorem rightPairing_independent :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    d.rightPairing symmetricLaws C unitorLaws twistLaws = e.rightPairing symmetricLaws C unitorLaws
      twistLaws := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  apply pairing_ext
  · exact Eq.trans (rightPairing_coev_eq symmetricLaws C unitorLaws twistLaws d)
      (Eq.trans (d.resolvedCoev_independent symmetricLaws unitorLaws e)
        (Eq.symm (rightPairing_coev_eq symmetricLaws C unitorLaws twistLaws e)))
  · exact Eq.trans (rightPairing_ev_eq symmetricLaws C unitorLaws twistLaws d)
      (Eq.trans (congrArg dagger (d.resolvedEvAdjoint_independent symmetricLaws unitorLaws twistLaws e))
        (Eq.symm (rightPairing_ev_eq symmetricLaws C unitorLaws twistLaws e)))

theorem rightPairing_geometric (a : A.HSProjector)
    (r : SectorResolution (ofProjector.{w} A)) [Fintype r.occurrences] :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    r.rightPairing symmetricLaws C unitorLaws twistLaws = imageBarPair symmetricLaws C unitorLaws twistLaws
      a := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  apply pairing_ext
  · exact Eq.trans (rightPairing_coev_eq symmetricLaws C unitorLaws twistLaws r)
      (Eq.trans (r.resolvedCoev_geometric symmetricLaws unitorLaws a)
        (Eq.symm (imageBarPair_coev symmetricLaws C unitorLaws twistLaws a)))
  · exact Eq.trans (rightPairing_ev_eq symmetricLaws C unitorLaws twistLaws r)
      (Eq.trans (congrArg dagger (r.resolvedEvAdjoint_geometric symmetricLaws unitorLaws twistLaws a))
        (Eq.symm (imageBarPair_ev symmetricLaws C unitorLaws twistLaws a)))

theorem leftPairing_coev_eq :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (d.leftPairing symmetricLaws C unitorLaws twistLaws).coevaluation' = d.resolvedEvAdjoint symmetricLaws
      unitorLaws twistLaws := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  unfold resolvedEvAdjoint
  exact leftPairing_coev symmetricLaws C unitorLaws twistLaws d

theorem leftPairing_ev_eq :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (d.leftPairing symmetricLaws C unitorLaws twistLaws).evaluation' = dagger (d.resolvedCoev symmetricLaws
      unitorLaws) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  unfold resolvedCoev
  exact leftPairing_ev symmetricLaws C unitorLaws twistLaws d

theorem leftPairing_independent :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    d.leftPairing symmetricLaws C unitorLaws twistLaws = e.leftPairing symmetricLaws C unitorLaws twistLaws := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  apply pairing_ext
  · exact Eq.trans (leftPairing_coev_eq symmetricLaws C unitorLaws twistLaws d)
      (Eq.trans (d.resolvedEvAdjoint_independent symmetricLaws unitorLaws twistLaws e)
        (Eq.symm (leftPairing_coev_eq symmetricLaws C unitorLaws twistLaws e)))
  · exact Eq.trans (leftPairing_ev_eq symmetricLaws C unitorLaws twistLaws d)
      (Eq.trans (congrArg dagger (d.resolvedCoev_independent symmetricLaws unitorLaws e))
        (Eq.symm (leftPairing_ev_eq symmetricLaws C unitorLaws twistLaws e)))

theorem leftPairing_geometric (a : A.HSProjector)
    (r : SectorResolution (ofProjector.{w} A)) [Fintype r.occurrences] :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    r.leftPairing symmetricLaws C unitorLaws twistLaws = barProjectionPair symmetricLaws C unitorLaws twistLaws
      a := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  apply pairing_ext
  · exact Eq.trans (leftPairing_coev_eq symmetricLaws C unitorLaws twistLaws r)
      (Eq.trans (r.resolvedEvAdjoint_geometric symmetricLaws unitorLaws twistLaws a)
        (Eq.symm (barProjectionPair_coev symmetricLaws C unitorLaws twistLaws a)))
  · exact Eq.trans (leftPairing_ev_eq symmetricLaws C unitorLaws twistLaws r)
      (Eq.trans (congrArg dagger (r.resolvedCoev_geometric symmetricLaws unitorLaws a))
        (Eq.symm (barProjectionPair_ev symmetricLaws C unitorLaws twistLaws a)))

end SectorResolution
end Wormholes.TracePairingData.CBU

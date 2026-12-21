module

public import Wormholes.BUImageDuality
public import Wormholes.BUFiniteResolution
public import Wormholes.BUMonoidalLinear
public import Wormholes.FiniteSumPairing

/-!
# Duality for a finite sector resolution

Sum the geometric pairings with the inclusions and their actual
conjugates. Both resolutions come from the same family of isometries,
so the object opposite X in either pairing is exactly its conjugate.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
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

variable (d : SectorResolution X) [Fintype d.occurrences]

/-- The evaluation and coevaluation use a sum over occurrences.
Repeated copies of one sector enter separately. -/
@[instance_reducible] def rightPairing :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing X (barObject symmetricLaws unitorLaws X) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws C unitorLaws
  finiteSumPairing
    (A := fun i : d.occurrences => ofProjector.{w} i.val.obj)
    (B := fun i => barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj))
    (fun i => imageBarPair symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => i.val.inclusion) (fun i => dagger i.val.inclusion)
    (fun i => barMap symmetricLaws unitorLaws i.val.inclusion) (fun i => dagger (barMap symmetricLaws
      unitorLaws i.val.inclusion))
    (fun i => i.val.isometry)
    (fun i j h => d.orthogonal i.property j.property (fun e => h (Subtype.ext e)))
    d.sum_id (d.bar_isometry symmetricLaws unitorLaws) (fun _ _ h => d.bar_orthogonal symmetricLaws unitorLaws
      h) (d.sum_bar_id symmetricLaws unitorLaws)

/-- Sum ev_μ† and coev_μ† over the summands to give the pairing in the reverse order. -/
@[instance_reducible] def leftPairing :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing (barObject symmetricLaws unitorLaws X) X :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws C unitorLaws
  finiteSumPairing
    (A := fun i : d.occurrences => barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj))
    (B := fun i => ofProjector.{w} i.val.obj)
    (fun i => barProjectionPair symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders
      i.val.minimal))
    (fun i => barMap symmetricLaws unitorLaws i.val.inclusion) (fun i => dagger (barMap symmetricLaws
      unitorLaws i.val.inclusion))
    (fun i => i.val.inclusion) (fun i => dagger i.val.inclusion)
    (d.bar_isometry symmetricLaws unitorLaws) (fun _ _ h => d.bar_orthogonal symmetricLaws unitorLaws h)
      (d.sum_bar_id symmetricLaws unitorLaws)
    (fun i => i.val.isometry)
    (fun i j h => d.orthogonal i.property j.property (fun e => h (Subtype.ext e)))
    d.sum_id

end SectorResolution

end Wormholes.TracePairingData.CBU
